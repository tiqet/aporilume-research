"""Frozen exact checks for cubic projection. No spectral optimization."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, prod
from resource import getrusage, RUSAGE_SELF
from simulations.ray import conference, diag, matrix, mul, schur, terms


def family(s):
    s = F(s)
    m = 1+(4-2*s)/(s*s-2)
    b = 1+s*(m-1)
    assert b>0 and m>0 and 1+b*b==2*m*m
    S = conference()
    return matrix(6,lambda i,j: S[i][j]*(1 if max(i,j)<2 else b if min(i,j)>=2 else m))


def radius(b):
    return max(sum(abs(x-5*(i==j)) for j,x in enumerate(row))
               for i,row in enumerate(mul(b,b)))


def newton(b):
    traces,coeff = [],[F(1)]
    power = b
    for k in range(1,len(b)+1):
        traces.append(sum(diag(power)))
        coeff.append(-F(sum(x*y for x,y in zip(coeff,reversed(traces))),k))
        power = mul(power,b)
    return coeff


def squarefree(p):
    a = list(map(F,p))
    b = [(len(a)-1-i)*x for i,x in enumerate(a[:-1])]
    while b:
        while len(a)>=len(b):
            factor = a[0]/b[0]
            for i,x in enumerate(b):
                a[i] -= factor*x
            while a and not a[0]:
                a.pop(0)
        a,b = b,a
    return len(a)==1


def triangles(b,I):
    return sum(b[i][j]*b[j][l]*b[l][i] for i,j,l in combinations(I,3))


def project(n,sets,scores):
    """Orthogonal residual by unnormalized Gram-Schmidt on all k-sets."""
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v,strict=True))
    def subtract(u,v):
        r = dot(u,v)/dot(v,v)
        return [x-r*y for x,y in zip(u,v,strict=True)]
    basis = []
    result = list(scores)
    for i,j in combinations(range(n),2):
        col = [F(i in I and j in I) for I in sets]
        for v in basis:
            col = subtract(col,v)
        basis.append(col)
        result = subtract(result,col)
    assert all(not dot(result,v) for v in basis)
    return result


def audit(b,k,constant=False):
    n = len(b)
    ids = range(n)
    sets = list(combinations(ids,k))
    assert not sum(diag(b))
    # Cache principal determinants by Leibniz expansion. No Schur solver here.
    def minor(I):
        return sum((-1)**sum(i>j for i,j in combinations(p,2))*
                   prod(b[i][j] for i,j in zip(I,p)) for p in permutations(I))
    minors = {I:minor(I) for j in range(n+1) for I in combinations(ids,j)}
    def coeff(I):
        return [sum(minors[J] for J in combinations(I,j)) for j in range(len(I)+1)]
    full = coeff(tuple(ids))
    poly = newton(b)
    assert [(-1)**j*x for j,x in enumerate(full)]==poly
    def series(num,den):
        values = []
        for j in range(4):
            values.append(F(num[j]-sum(den[j-i]*v for i,v in enumerate(values)),den[0]))
        return values
    def elementary(l):
        return [comb(n-j,l-j)*full[j] for j in range(4)]
    y = series([(k+1)*v for v in elementary(k+1)],elementary(k))
    b2 = mul(b,b)
    factor = F(k*(n-k),n*(n-1))
    assert y==[n-k,0,-factor*sum(diag(b2)),factor*F(k-1,n-2)*sum(diag(mul(b2,b)))]
    eps = F(1,128)
    norm = max(sum(map(abs,row)) for row in b)
    assert eps*norm<1
    K = matrix(n,lambda i,j: (i==j)+eps*b[i][j])
    scores = [[],[],[]]
    for I in sets:
        extended = [coeff(tuple(sorted(I+(j,)))) for j in ids if j not in I]
        err = series([sum(row) for row in zip(*extended)],coeff(I))
        x,z = terms(b,I)
        assert err==[n-k,-sum(b[i][i] for i in I),-x,z]
        if constant:
            assert x==-y[2]
        exact = schur(K,I,[F(1)]*n)[1]
        assert 0<=sum(c*eps**j for j,c in enumerate(err))-exact<=eps**4*x*norm**2/(1-eps*norm)
        for j in range(1,4):
            scores[j-1].append(y[j]-err[j])
    N = len(sets)
    assert sum(scores[0])==0 and sum(scores[1])==-N*factor*sum(x*x for x in diag(b))
    if not any(diag(b)):
        assert not sum(scores[2])
    assert all(not any(project(n,sets,v)) for v in scores[:2])
    residual = project(n,sets,scores[2])
    assert residual==project(n,sets,[6*triangles(b,I) for I in sets])
    return N,sum(x*x for x in residual)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    count = 0
    for n in (6,7):
        for mode in ('hollow','centered','constant'):
            def entry(i,j):
                if i==j:
                    return 2*i-n+1 if mode=='centered' else 0
                return 1 if mode=='constant' else (i+1)*(j+1)%7-3
            for k in range(3,n-2):
                N,sq = audit(matrix(n,entry),k,mode=='constant')
                count += N
                print(n,k,mode,sq)
                if mode=='constant':
                    assert not sq
    S = conference()
    N,sq = audit(matrix(6,lambda i,j: S[i][j] if i*j else 0),3,True)
    count += N
    print('isolate',sq)
    for s in (F(2),F(2001,1000),F(201,100),F(21,10),F(5,2)):
        b = family(s)
        N,sq = audit(b,3,True)
        count += N
        simple = squarefree(newton(b))
        assert simple==(s!=2)
        print(s,'simple',simple,'radius bound',radius(b),'projected squared norm',sq)
    print('subsets',count,getrusage(RUSAGE_SELF))
