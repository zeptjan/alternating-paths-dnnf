"""Integer checks. Small constants exercise arithmetic only, never expander existence."""
from itertools import product
assert __debug__
arrays=0
for k in range(1,7):
    for sizes in product(range(1,9),repeat=k):
        m=sum(sizes)
        c=sum(h*(1<<h) for h in sizes)
        q,r=divmod(m,k)
        assert c >= ((k-r)*q+2*r*(q+1))*(1<<q)
        assert c >= k*q*(1<<q)
        arrays+=1
splits=0
for R in [2,3,4,9,17,127,1<<20]:
    for n in range(2,601):
        for k in range(1,(2*n-1)//3+1):
            if n>R*k:continue
            d=2*n-3*k
            j=d//(2*R-3)
            assert 0<=j<=k and R*j<=n
            a,b=divmod(k-j,2)
            c=n-R*j-3*a-2*b
            assert c>=0 and 6*a+2*b<=2*(n-R*j) and 2*a+b+j==k
            splits+=1
for h in range(2,1001):
    assert 84*h*(1<<h) <= (h+7)*(1<<(h+7))
print('PASS widths',arrays,'splits',splits,'fit tests',999)
