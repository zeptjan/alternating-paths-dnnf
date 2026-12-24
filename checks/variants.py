"""Finite comparisons on the literal alternating fixtures from blocks.py."""
from itertools import product
done=0
def variants(adj,A,B,s,t,lanes,ordered):
    global done
    # Every original arc gets a distinct bit. Keep the old unary flag separately.
    rows=[{} for _ in adj]
    for u,row in enumerate(adj):
        for v,c,o in row:rows[u][v]=(c,o,(u,v))
    def traces(G):
        found=set()
        Q=[(s,'',frozenset([s]),frozenset())]
        while Q:
            u,prev,S,F=Q.pop()
            if u==t:
                assert F not in found
                found.add(F);continue
            for v,(color,o,bit) in G[u].items():
                if color!=prev and v not in S:
                    Q.append((v,color,S|{v},F|({bit} if bit is not None else set())))
        return found
    exact=traces(rows)
    # Reconstruct right branches as arc sets and their internal vertices.
    def routes(u,v,c):
        opts=[]
        for x,(label,o,key) in rows[u].items():
            if label!=c:continue
            bits={key};inside=set()
            while x!=v:
                assert x not in inside
                inside.add(x)
                [(x,label,key)]=[(y,lab,key) for y,(lab,o,key) in rows[x].items() if lab!=label]
                bits.add(key)
            opts.append((inside,bits))
        return opts
    left=[routes(u,v,'1') for u,v in zip(A,A[1:])]
    right=[routes(u,v,'0') for u,v in zip(B,B[1:])]
    assert sum(map(len,left))==len(lanes)
    common={(s,A[0]),(A[-1],B[0]),(B[-1],t)}
    factors=set()
    for choice in product(*left):
        used=set().union(*(x for x,_ in choice))
        fixed=common.union(*(y for _,y in choice))
        parts=[[bits for vertices,bits in branch if not vertices&used] for branch in right]
        supports=[fixed]+[set().union(*part) for part in parts]
        assert sum(map(len,supports))==len(set().union(*supports))
        for picks in product(*parts):factors.add(frozenset(fixed.union(*picks)))
    assert exact==factors
    # Incoming and outgoing comb trees. New wires are fixed and have no old bit.
    G=[row.copy() for row in rows]
    def new():
        G.append({});return len(G)-1
    for a in A:
        for incoming in [True,False]:
            endpoints=([u for u,row in enumerate(G) if a in row] if incoming else list(G[a]))
            root=a
            while len(endpoints)>2:
                endpoints.pop(0)
                mid=new();node=new()
                if incoming:
                    G[node][mid]=('1',0,None);G[mid][root]=('0',0,None)
                    for u in endpoints:G[u][node]=G[u].pop(root)
                else:
                    G[root][mid]=('1',0,None);G[mid][node]=('0',0,None)
                    for v in endpoints:G[node][v]=G[root].pop(v)
                root=node
    assert max(map(len,G))<=2 and sum(map(len,G))<2*len(G)
    incoming=[0]*len(G)
    for row in G:
        for v in row:incoming[v]+=1
    assert max(incoming)<=2 and traces(G)==exact
    cut=set(A[1:])
    for u in cut:
        for v in G[u]:incoming[v]-=1
    Q=[v for v,d in enumerate(incoming) if not d and v not in cut]
    for u in Q:
        for v in G[u]:
            incoming[v]-=1
            if not incoming[v] and v not in cut:Q.append(v)
    assert len(Q)+len(cut)==len(G)
    done+=1
