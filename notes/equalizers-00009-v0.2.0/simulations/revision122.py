"""One fixed six-dimensional witness; decimal search, rational root checks."""
from decimal import Decimal as D, localcontext, getcontext
from fractions import Fraction as F
from itertools import combinations, permutations
from math import isqrt, prod
from simulations import transverse103 as old

V, EDGES = old.V, old.EDGES
TIMES = ('0', '1e-10', '1e-6', '1e-4')


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def mm(x,y):
    cols=list(zip(*y,strict=True))
    return [[dot(row,col) for col in cols] for row in x]


def inverse(a):
    n=len(a)
    rows=[row[:] + [type(row[0])(int(i==j)) for j in range(n)] for i,row in enumerate(a)]
    for i in range(n):
        h=max(range(i,n),key=lambda j:abs(rows[j][i]))
        rows[i],rows[h]=rows[h],rows[i]
        if not rows[i][i]:
            raise ZeroDivisionError('singular pivot')
        rows[i]=[x/rows[i][i] for x in rows[i]]
        for j in range(n):
            if j!=i:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [row[n:] for row in rows]


def eigen(a):
    a=[row[:] for row in a]
    pairs=list(combinations(range(len(a)),2))
    for _ in range(1200):
        i,j=max(pairs,key=lambda p:abs(a[p[0]][p[1]]))
        if abs(a[i][j])<D(10)**(6-getcontext().prec):
            return sorted(row[h] for h,row in enumerate(a))
        tau=(a[j][j]-a[i][i])/(2*a[i][j])
        t=(1 if tau>=0 else -1)/(abs(tau)+(1+tau*tau).sqrt())
        c=1/(1+t*t).sqrt()
        for h,row in enumerate(a):
            if h not in (i,j):
                x,y=row[i],row[j]
                row[i]=a[i][h]=c*(x-t*y)
                row[j]=a[j][h]=c*(y+t*x)
        a[i][i]-=t*a[i][j]
        a[j][j]+=t*a[i][j]
        a[i][j]=a[j][i]=D(0)
    raise ArithmeticError('Jacobi iteration limit')


def powers(x):
    p=[x]
    for _ in range(5):
        p.append(mm(p[-1],x))
    return p


def traces(x):
    return [sum(a[i][i] for i in V) for a in powers(x)[1:]]


def sv(b):
    j=[]
    for m,p in enumerate(powers(b)[:-1],2):
        row=[m*sum(p[i][h]/b[i][h] for h in V if h!=i) for i in V]
        norm=D(dot(row,row)).sqrt()
        j.append([x/norm for x in row])
    return [D(x).sqrt() for x in reversed(eigen(mm(j,list(zip(*j)))))]


def symmetric(edges,diag):
    x=[[diag[i] if i==j else 0 for j in V] for i in V]
    for (i,j),u in zip(EDGES,edges,strict=True):
        x[i][j]=x[j][i]=u
    return x


def matrix(z,t):
    d=z[15:]+[-sum(z[15:])]
    return symmetric(z[:15],[t*v for v in d]),d


def system(z,k,t,target):
    x,d=matrix(z,t)
    f=[]; jac=[]
    for I in combinations(V,k):
        J=[i for i in V if i not in I]
        a=[[int(i==j)+t*x[i][j] for j in I] for i in I]
        c=[[x[i][j] for j in J] for i in I]
        h=mm(inverse(a),c)
        f.append(sum(d[i] for i in I)+sum(dot(u,v) for u,v in zip(h,c)))
        # d tr(C' A^-1 C) = 2 <H,dC> - <HH',dA>.
        grad=[[0*t for _ in V] for _ in V]
        for i,u in zip(I,h):
            for j,v in zip(I,h):
                grad[i][j]=-t*dot(u,v)
            for j,vv in zip(J,u):
                grad[i][j]=grad[j][i]=vv
        g=[int(i in I)+t*grad[i][i] for i in V]
        jac.append([2*grad[i][j] for i,j in EDGES]+[v-g[5] for v in g[:5]])
    f=[u-f[-1] for u in f[:-1]]
    jac=[[a-b for a,b in zip(row,jac[-1])] for row in jac[:-1]]
    p=powers(x)
    for m in range(2,7):
        q=p[m-2]
        f.append(sum(p[m-1][i][i] for i in V)-target[m-2])
        jac.append([2*m*q[i][j] for i,j in EDGES]+[m*t*(q[i][i]-q[5][5]) for i in range(5)])
    weights=[(5*int(4 in e)-1)*(t*0+1)/20 for e in EDGES]
    f.append(sum(w*y*y for w,y in zip(weights,z))-(t*0+504)/1000)
    jac.append([2*w*y for w,y in zip(weights,z)]+[0*t]*5)
    return f,jac


def det(a):
    n=len(a)
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2))*
               prod(a[i][j] for i,j in enumerate(p)) for p in permutations(range(n)))


def direct(K,k):
    errors=[]; weights=[]
    for I in combinations(V,k):
        a=[[K[i][j] for j in I] for i in I]
        weights.append(det(a))
        inv=inverse(a)
        err=0
        for i in V:
            if i not in I:
                c=[K[i][j] for j in I]
                err+=K[i][i]-dot(c,[dot(row,c) for row in inv])
        errors.append(err)
    return errors,dot(weights,errors)/sum(weights)


def scores(x,t,k,a):
    K=[[int(i==j)+t*x[i][j] for j in V] for i in V]
    errors,w=direct(K,k)
    lam=[1+t*y for y in a]
    def e(j):
        return sum(prod(s) for s in combinations(lam,j))
    y=(k+1)*e(k+1)/e(k)
    return y, max(abs(u-y) for u in errors), abs(w-y), y-min(errors)


def solve(b,k,t):
    z=[b[i][j] for i,j in EDGES]+[(2*k-6)*D(2*i-5)/2000 for i in range(5)]
    target=traces(b)
    for step in range(21):
        if max(map(abs,z))>2:
            raise ArithmeticError('left box')
        f,j=system(z,k,t,target)
        err=max(map(abs,f))
        print(err,end=' ')
        c=inverse(j)
        if err<D('1e-65'):
            return z,c
        if step<20:
            z=[a-dot(row,f) for a,row in zip(z,c)]
    raise ArithmeticError('Newton iteration limit')


def certify(z,c,k,t):
    # No rounded eigenvalue or floating residual enters this acceptance check.
    if len(z)!=20 or len(c)!=20 or any(len(row)!=20 for row in c) or k not in (2,4):
        return False
    scale=10**80
    b=symmetric([old.sign(i,j)*F(isqrt((1000+i+j)*scale**2//1000),scale)
                 for i,j in EDGES],[F(0)]*6)
    exact=[F(v) for v in z]
    c=[[F(y) for y in row] for row in c]
    f,j=system(exact,k,F(t),traces(b))
    norm=max(sum(map(abs,row)) for row in c)
    defect=max(sum(abs(y-int(i==h)) for h,y in enumerate(row)) for i,row in enumerate(mm(c,j)))
    # Telescoping powers: both B norms < 6, truncation norm <= 5/scale.
    assert 6*6*6**5*5*10**70 < scale
    err=max(map(abs,f))+F(1,10**70)
    print('rational checks (display rounded)',*(f'{float(v):.6e}' for v in (err,norm,defect)))
    # Conditional on the analytic derivative bounds in the accompanying proof.
    radius=F(1,10**22)
    q=defect+norm*10**9*radius
    return (abs(t)<=D('1e-4') and max(map(abs,exact))<F(3,2) and err<=F(1,10**50)
            and norm<=10**12 and defect<F(1,4) and q<1 and norm*err<(1-q)*radius)


def accept(error,passed):
    return passed and error<D('1e-45')


def compare(low,high):
    expected={'R0'} | {(k,t) for t in TIMES for k in (2,4)} | {(3,t) for t in TIMES[1:]}
    if low.keys()!=expected or high.keys()!=expected:
        raise ArithmeticError('missing or rejected case')
    for key in low:
        change=max(abs(u-v) for u,v in zip(low[key],high[key],strict=True))
        print('precision difference',key,change)
        if change>=D('1e-40'):
            raise ArithmeticError('precision disagreement')


def run(precision):
    getcontext().prec=precision
    b=symmetric([old.sign(i,j)*(D(1000+i+j)/1000).sqrt() for i,j in EDGES],[D(0)]*6)
    a=eigen(b); s=sv(b)
    print('precision',precision,'spectrum',*a)
    print('normalized singular values',*s,'condition',s[0]/s[-1])
    if not s[-1]>0:
        raise ArithmeticError('nonpositive singular value')
    results: dict[str | tuple[int,str],list]={'R0':s+a}
    for ts in TIMES:
        t=D(ts)
        for k in (2,4):
            print('R1',k,ts,end=' ')
            try:
                z,c=solve(b,k,t)
            except ArithmeticError as exc:
                print('FAIL',exc)
                continue
            x,_=matrix(z,t)
            sp=max(abs(v-u) for u,v in zip(eigen(x),a))
            y,res,mean,_=scores(x,t,k,a)
            print('y',y,'Schur,mean,spectrum',res,mean,sp)
            passed=True
            if precision==120:
                print('center',k,ts,*z)
                passed=certify(z,c,k,t)
                print('certificate',k,ts,passed)
            if not accept(max(res,mean,sp),passed):
                print('FAIL accuracy or certificate')
                continue
            results[k,ts]=z
        if t:
            y,_,mean,gap=scores(b,t,3,a)
            print('R2',ts,'y',y,'mean residual',mean,'trial/t^3',gap/t**3)
            if mean>=D('1e-45'):
                raise ArithmeticError('weighted mean')
            results[3,ts]=[gap/t**3]
    return results


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('enable assertions')
    print('R0',old.certificate(),'reflection',old.reflection())
    with localcontext():
        low=run(90); high=run(120)
        compare(low,high)
