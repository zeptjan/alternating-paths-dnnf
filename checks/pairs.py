"""Exact finite test of the paired-triangle case on six vertices.
The two internal bidirected triangles allow at most one vertex apiece.
A choice of one from each works exactly when at least one of the two
possible joining arcs is absent. Thus the maximum order is either 1 or 2.
Only the internal triangle arcs are fixed in this test.
"""
from collections import Counter
from itertools import product
from math import comb
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
choices = list(product(range(3),range(3,6)))
counts = Counter()
for mask in range(1 << 18):
    joins = {(u,v) for j,(x,y) in enumerate(choices)
             for i,(u,v) in enumerate(((x,y),(y,x))) if mask & (1<<(2*j+i))}
    a = 1 + int(any((x,y) not in joins or (y,x) not in joins for x,y in choices))
    q = 2 if not joins else 0
    n,m = 6,12+len(joins)
    B,L,D = n-3*q,2*n-m,3*a-n
    diff = 14*D - B - 6*L
    assert diff == 3*(14*a+2*m+q-9*n)
    assert diff >= 0
    assert (diff == 0) == (len(joins) in (0,1))
    counts[len(joins),diff] += 1
assert sum(counts.values()) == 2**18
for i in range(19):
    assert sum(cnt for (j,d),cnt in counts.items() if i==j) == comb(18,i)
print('All cross-arc sets tested:',sum(counts.values()))
print('Equality with no cross arcs:',counts[0,0])
print('Equality with one cross arc:',counts[1,0])
print('Equality with two or more cross arcs:',sum(cnt for (j,d),cnt in counts.items() if j>1 and d==0))
print('Smallest positive difference:',min(d for j,d in counts if d>0))
