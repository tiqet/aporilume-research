"""Frozen fixed-ray diagnostics; no orbit search. Run without -O."""
from fractions import Fraction as F
from itertools import combinations
from resource import RUSAGE_SELF, getrusage
from simulations.schur import schur


def matrix(n, f):
    return [[F(f(i,j)) for j in range(n)] for i in range(n)]


def mul(a,b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def diag(b):
    return [row[i] for i,row in enumerate(b)]


def bracket(a,b):
    p,q = mul(a,b),mul(b,a)
    return matrix(len(b), lambda i,j: p[i][j]-q[i][j])


def tree(b,root=0):
    order = [root]
    parent = {}
    for i in order:
        for j,x in enumerate(b[i]):
            if x and j not in order:
                order.append(j)
                parent[j] = i
    return order,parent


def connect(b):
    n = len(b)
    root = next((i for i,row in enumerate(b) if any(row)),None)
    if root is None:
        raise ValueError('zero orbit has no incident vertex')
    while True:
        order,_ = tree(b,root)
        if len(order)==n:
            return b
        j = next(x for x in range(n) if x not in order)
        r = matrix(n,lambda x,y: x==y)
        r[root][root] = r[j][j] = F(4,5)
        r[j][root],r[root][j] = F(3,5),F(-3,5)
        old = b
        b = mul(mul(r,b),list(zip(*r)))
        assert not any(diag(b)) and len(tree(b,root)[0])>len(order)
        assert all(not x or b[i][j] for i,row in enumerate(old) for j,x in enumerate(row))


def tangent(b,c):
    order,parent = tree(b)
    if len(order)!=len(b) or sum(c):
        raise ValueError('need connected support and zero total')
    a = matrix(len(b),lambda i,j: 0)
    flow = list(c)
    for i in reversed(order[1:]):
        j = parent[i]
        a[i][j] = flow[i]/(2*b[i][j])
        a[j][i] = -a[i][j]
        flow[j] += flow[i]
    assert diag(bracket(a,b))==list(c)
    return a


def conference():
    return matrix(6,lambda i,j: 0 if i==j else 1 if not i*j or (i-j)%5 in (1,4) else -1)


def triangle(n):
    gram = ((2,1,-1),(1,2,1),(-1,1,2))
    p = matrix(n,lambda i,j: F(gram[i%3][j%3],n))
    assert mul(p,p)==p
    return matrix(n,lambda i,j: p[i][j]-F(2*(i==j),n))


def terms(b,I):
    outside = set(range(len(b))).difference(I)
    cut = sum(b[i][j]**2 for i in I for j in outside)
    cubic = sum(b[i][j]*b[i][l]*b[l][j] for i in I for l in I for j in outside)
    return cut,cubic


def mean_cut(b,k):
    n = len(b)
    return F(k*(n-k),n*(n-1))*sum(x*x for row in b for x in row)


def audit(name,b):
    n = len(b)
    ids = range(n)
    norm = max(sum(map(abs,row)) for row in b)
    assert not any(diag(b)) and b==list(map(list,zip(*b)))
    c = [1]*(n-1)+[1-n]
    if len(tree(b)[0])==n:
        tangent(b,c)
    if name=='conference':
        assert mul(b,b)==matrix(n,lambda i,j: 5*(i==j))
        # A nonzero circulation gives a hollow first derivative.
        a = matrix(n,lambda i,j: 0)
        for i,j in [(0,1),(1,2),(2,0)]:
            a[i][j] = 1/b[i][j]
            a[j][i] = -a[i][j]
        h = bracket(a,b)
        assert not any(diag(h)) and any(map(any,h))
        second = [x/2 for x in diag(bracket(a,h))]
        u = tangent(b,[x-y for x,y in zip(c,second)])
        assert [x+y for x,y in zip(diag(bracket(u,b)),second)]==c
    counts = 0
    for k in range(2,n-1):
        table = {I:terms(b,I) for I in combinations(ids,k)}
        cuts = [x for x,_ in table.values()]
        avg = mean_cut(b,k)
        assert sum(cuts)==len(cuts)*avg
        assert all(x==sum(b[i][j]**2 for j in I for i in ids if i not in I)
                   for I,(x,_) in table.items())
        if name=='star':
            assert all(x-(n-2*k)*((0 in I)-F(k,n))==avg for I,(x,_) in table.items())
            assert k!=2 or len(set(cuts))>1
        if name=='conference' and k==3:
            assert {z for x,z in table.values()}=={-6,6}
            assert all(sum(z for I,(_,z) in table.items() if i in I and j in I)==0
                       for i,j in combinations(ids,2))
        for eps in (F(1,16),F(1,128)):
            assert eps*norm<1
            K = matrix(n,lambda i,j: (i==j)+eps*b[i][j])
            total = mass = F(0)
            best = F(n)
            for I,(x,z) in table.items():
                d,err = schur(K,I,[F(1)]*n)
                assert 0<=n-k-eps**2*x+eps**3*z-err<=eps**4*x*norm**2/(1-eps*norm)
                total += d*err
                mass += d
                best = min(best,err)
                counts += 1
            # Principal extension identity, using the next order directly.
            assert total==(k+1)*sum(schur(K,I,[F(1)]*n)[0] for I in combinations(ids,k+1))
            if name=='triangle' and k==2:
                scale = 1-2*eps/n
                t = eps/scale
                assert best==scale*(n-4+(1+t)*(1/(1+t/n)+1/(1+3*t/n)))
                assert max(cuts)-avg==F(2*(n-3),n*n*(n-1))
                assert (total/mass-best)>0
            if name=='conference' and k==3:
                assert best==n-k-eps**2*(1/(1+2*eps)+8/(1-eps))
                assert abs((total/mass-best)/eps**3-6)<100*eps
    print(name,n,counts)
    return counts


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    total = audit('path',matrix(5,lambda i,j: max(i,j) if abs(i-j)==1 else 0))
    for n in (6,5):
        b = matrix(n,lambda i,j: 1+i//2 if i^1==j and (n==6 or i<2) else 0)
        total += audit('blocks',b)+audit('joined',connect(b))
    total += audit('star',matrix(5,lambda i,j: (i==0)!=(j==0)))
    total += audit('conference',conference())
    for n in (6,9,12):
        total += audit('triangle',triangle(n))
    print('primary subsets',total,getrusage(RUSAGE_SELF))
