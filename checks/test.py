"""Construct literal coloured digraphs for the block proof. No dependence on Paper IV."""
from itertools import combinations, product
from collections import deque
assert __debug__
def build(n,edges,h,rule):
    H, a,b,L,D,M=rule
    adj=[]
    def node():
        adj.append({})
        return len(adj)-1
    def chain(u,v,word,idx=None):
        for j,c in enumerate(word):
            w=node() if j<len(word)-1 else v
            assert u!=w and w not in adj[u]
            adj[u][w]=(c,idx if j==0 else None)
            u=w
    def link(points,word):
        for u,v in zip(points,points[1:]): chain(u,v,word)
    groups=[list(range(start,min(n,start+h))) for start in range(0,n,h)]
    A=[node() for i in range(len(groups)+1)]
    B=[node() for i in range(n+len(edges)+1)]
    s,t=node(),node()
    chain(s,A[0],[a]); chain(A[-1],B[0],M); chain(B[-1],t,[b])
    slots=[[(i,1)] for i in range(n)]+[[(u,0),(v,0)] for u,v in edges]
    lanes={(g,z):[] for g,J in enumerate(groups) for z in range(1<<len(J))}
    for j,slot in enumerate(slots):
        if j<n: chain(B[j],B[j+1],D,j)
        for i,wrong in slot:
            g=i//h
            route=[B[j]]
            for z in range(1<<len(groups[g])):
                if z>>(i%h)&1==wrong:
                    token=node()
                    lanes[g,z].append(token)
                    route.append(token)
            link(route+[B[j+1]],D)
    for (g,z),tokens in lanes.items():
        link([A[g]]+tokens+[A[g+1]],L)
    # Test the supplied feedback set by Kahn's algorithm on the full host.
    removed=set(A[1:])
    deg={i:0 for i in range(len(adj)) if i not in removed}
    bits=[]
    for i,row in enumerate(adj):
        for j,(c,k) in row.items():
            if k is not None: bits.append(k)
            if i in deg and j in deg: deg[j]+=1
    assert sorted(bits)==list(range(n))
    q=deque(i for i,v in deg.items() if v==0)
    seen=0
    while q:
        i=q.popleft()
        seen+=1
        for j in adj[i]:
            if j in deg:
                deg[j]-=1
                if deg[j]==0: q.append(j)
    assert seen==len(deg)
    T=sum(len(l) for l in lanes.values())
    assert T==sum((1+sum(i in e for e in edges))*(1<<(len(J)-1)) for J in groups for i in J)
    r=len(edges)
    assert sum(map(len,adj))==len(L)*(T+len(lanes))+len(D)*(T+2*(n+r))+len(M)+2
    if len(L)==len(D)==2 and len(M)==1:
        assert len(adj)==3*T+len(lanes)+len(groups)+3*(n+r)+4
        assert sum(map(len,adj))<=2*len(adj)
    return adj,s,t

def reach(adj,s,t,H,mask,simple):
    stack=[(s,None,1<<s if simple else 0)]
    seen=set()
    while stack:
        u,last,used=stack.pop()
        if u==t: return True
        if not simple:
            if (u,last) in seen: continue
            seen.add((u,last))
        for v,(c,k) in adj[u].items():
            if used>>v&1: continue
            if last is not None and (last,c) not in H: continue
            if k is not None and not (mask>>k&1): continue
            stack.append((v,c,used|(1<<v) if simple else 0))
    return False
def check(n,E,h,rule):
    a,s,t=build(n,E,h,rule)
    H=rule[0]
    assert reach(a,s,t,H,0,False)
    for x in range(1<<n):
        got=reach(a,s,t,H,x,True)
        want=all(((x>>i)|(x>>j))&1 for i,j in E)
        assert got==want,(n,E,h,rule,x)
    return 1<<n
if __name__=='__main__':
    for name,rule,top in [
       ('digon',({(0,1),(1,0)},0,0,[1,0],[0,1],[1]),4),
       ('unequal cycles',({(0,1),(1,0),(0,2),(2,3),(3,0)},0,0,[1,0],[0,2,3],[1,0,2,3]),3),
       ('S',(set(product(range(3),repeat=2))-{(0,2),(2,0)},0,2,[0,0],[2,2],[1]),3),
       ('R',(set(product(range(3),repeat=2))-{(0,2)},0,2,[0,0],[2,2],[1]),3)]:
        count=templates=0
        for n in range(1,top+1):
            P=list(combinations(range(n),2))
            for mask in range(1<<len(P)):
                E=[e for i,e in enumerate(P) if mask>>i&1]
                for h in range(1,n+1):
                    count+=check(n,E,h,rule)
                    templates+=1
        print(name,templates,'templates',count,'assignments passed',flush=True)
