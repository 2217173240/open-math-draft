"""Independent exact C2 tests. Python 3.9+, standard library. No solver imports."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import re

if not __debug__:
    raise SystemExit("Assertions must be enabled.")
ROOT = Path(__file__).resolve().parents[1]
BASE = {0: 1, 1: -2, 2: -1}

def lift(delta, scale):
    assert 0 not in delta
    return {i: BASE.get(i, 0) + scale*delta.get(i, 0) for i in set(BASE) | set(delta)}

def series(rho, limit):
    """Weighted binary partitions of n. Group by the digit multiplying 2^0."""
    assert rho[0] == 1
    digits = [sorted((i,c) for i,c in rho.items() if i%2 == b and c) for b in (0,1)]
    g = [1]
    for n in range(1, limit+1):
        g.append(sum(c*g[(n-i)//2] for i,c in digits[n%2] if i <= n))
    return g

def via_subsets(a):
    """Leibniz sums grouped by the column subset assigned to the first rows."""
    n = len(a)
    w = [0]*(1 << n)
    w[0] = 1
    for mask in range(1,1 << n):
        i = bin(mask).count("1") - 1
        sign = 1
        for j in range(n-1,-1,-1):
            if mask & (1 << j):
                w[mask] += sign*a[i][j]*w[mask ^ (1 << j)]
                sign = -sign
    return w[-1]

def minor(g, n, offset=1):
    return via_subsets([[g[i+j+offset] for j in range(n)] for i in range(n)])

def orthogonal(g, limit):
    """Construct R_j = H_j times the monic degree-j orthogonal polynomial.
    Check EVERY subdiagonal moment directly, so no assumption about the
    three-term recurrence is needed. Multiplication of the Hankel matrix on
    the left by these coefficient rows is upper triangular. Its determinants
    prove d_{j+1}=H_{j+1} inductively even for signed moments.
    """
    past, cur, d, oldt = [], [1], 1, 0
    for j in range(limit):
        assert len(cur)==j+1 and cur[j]==d and d
        def inner(k):
            return sum(x*g[i+k+1] for i,x in enumerate(cur))
        assert all(inner(k)==0 for k in range(j))
        h = inner(j)
        assert h
        yield h
        if j+1 == limit:
            return
        t = inner(j+1)
        top = [0] + cur
        mid = cur + [0]
        tail = past + [0,0]
        new = []
        for a,b,c in zip(top,mid,tail):
            v,rem = divmod(h*d*a - (t*d-h*oldt)*b - h*h*c, d*d)
            assert rem == 0
            new.append(v)
        past,cur,d,oldt = cur,new,h,t

def v2(h):
    return (abs(h) & -abs(h)).bit_length()-1 if h else None

def target(n):
    return n-2 + (2,2,0,1,0,2)[n%6]

def determinants():
    rng = Random(0xC20206)
    cases = [('base',BASE,300), ('large-low',lift({1:-2**61,2:2**50,3:-9457},16),54),
             ('sparse',lift({95:-37,96:310,97:117,158:-13,159:71,160:9,2**17+3:-5},16),84),
             ('late',lift({191:1},16),96)]
    for deg in (2,3,7,8,9,15,16,31,32,63,64,127,143):
        delta={i:rng.randrange(-109,110) for i in range(1,deg+1)}
        delta[deg]=delta[deg] or 1
        cases.append(('dense-'+str(deg),lift(delta,16),72))
    counts = Counter()
    for name,p,nmax in cases:
        g=series(p,2*nmax-1)
        values=list(orthogonal(g,nmax))
        for n,h in enumerate(values,1):
            if n<=9:
                assert h == minor(g,n)
            assert v2(h)==target(n),(name,n,v2(h),target(n))
            counts[n%6]+=1
        if name=='base':
            first = values
            assert values[:5]==[-2,-17,-140,4100,89760]
            print('Base H1..H12',values[:12])
            print('Base valuations n=1..12',list(map(v2,values[:12])))
            assert minor(g,0)==1 and minor(g,1,0)==1 and minor(g,1,1)==-2 and minor(g,1,2)==-3
            print('H0=1. Unshifted, shifted once, shifted twice at n=1:',[minor(g,1,t) for t in (0,1,2)])
        if name=='late':
            assert values[:-1]==first[:95] and values[-1]==first[95]+16*first[94]
        print(name, 'degree',max(p), 'orders 1..'+str(nmax),'PASS')
    print('Nonzero and correct, by n mod 6:',[counts[i] for i in range(6)],'total',sum(counts.values()))
    # Use a different, division-free determinant for the entire small Boolean cube.
    for scale,width in [(16,11),(8,9)]:
        vals=[Counter() for _ in range((width+1)//2)]
        for bits in product((0,1), repeat=width):
            rho=lift(dict(enumerate(bits,1)),scale)
            g=series(rho,width)
            for n,count in enumerate(vals,1):
                h=minor(g,n)
                count[v2(h)]+=1
                if scale==16: assert v2(h)==target(n)
        print('scale',scale,'width',width,'valuation frequencies by order',[dict(c) for c in vals])
    for shift in [-16,-8,0,8,16]:
        g=series(lift({9:1},shift),9)
        h=minor(g,5)
        assert h == 89760+4100*shift
        print('rho_base + (%d)x^9'%shift,'H5',h,'v2',v2(h))
    assert minor(series(lift({9:1},8),9),5)==122560
    # Coefficientwise congruence cannot be replaced by equality as functions
    # on the residues: 8*x*(x-1) vanishes pointwise mod 16.
    for j in range(1,9):
        p=lift({j:-1,j+1:1},8)
        if any(v2(minor(series(p,11),n))!=target(n) for n in range(1,7)):
            n=next(n for n in range(1,7) if v2(minor(series(p,11),n))!=target(n))
            assert all(8*x**j*(x-1)%16==0 for x in range(16))
            print('Pointwise-only perturbation 8*x^%d*(x-1)'%j,'fails at n',n,'H',minor(series(p,11),n))
            break
    else:
        raise AssertionError('pointwise test found no witness')

def times_t(p):
    res=[0]*(len(p)+3)
    for i,x in enumerate(p):
        res[i+2]+=x
        res[i+3]+=x
    return res

def power(k):
    p=[1]
    for _ in range(k): p=times_t(p)
    return p

def table():
    tex=(ROOT/'paper/proof_han_C2.tex').read_text()
    lean=(ROOT/'Solution_Full.lean').read_text()
    rows=[]
    for x in tex.splitlines():
        if r'\mathtt{' not in x: continue
        parts=re.findall(r'\d+',x)
        assert len(parts)==9 and int(parts[0])==len(rows)
        rows.append((list(map(int,parts[1])),list(map(int,parts[2:4])),
                     [list(map(int,x)) for x in parts[4:8]],int(parts[-1])))
    assert len(rows)==9
    a=lean.split('private def dataRow')[1].split('private def code')[0]
    assert [[int(i) for i in r.split(',')] for r in re.findall(r'!\[([0-7,]+)\]',a)]==[r[0] for r in rows]
    for name,expected in [('left',[x[1][0] for x in rows]),('right',[x[1][1] for x in rows]),('mark',[x[3] for x in rows])]:
        part=lean.split('private def '+name+' ')[1].splitlines()[0]
        assert [int(i) for i in re.search(r'!\[([\d,]+)\]',part)[1].split(',')]==expected
    return rows

def certificate():
    # Compute integer L directly, for a whole interval. No state recursion.
    rows=table()
    m=70
    ell=[0]+series(BASE,12*m+30)
    exact=[]
    for k in range(4*m+4):
        exact.append(ell[:16])
        ell=[x+y for x,y in zip(ell[2:],ell[3:])]
    def direct(n): return [x%8 for x in exact[4*n]]
    vectors=[x[0] for x in rows]
    assert len({tuple(r) for r in vectors})==9
    hits=[vectors.index(direct(n)) for n in range(m+1)]
    reps=[hits.index(s) for s in range(9)]
    assert reps[0]==0 and hits.count(0)==1 and 2*max(reps)+1<=m
    t4=power(4)
    diff=[v-(t4[i//2] if i%2==0 else 0) for i,v in enumerate(power(8))]
    assert all(v%8==0 for v in diff)
    print('(T^8 - T(z^2)^4)/8',[(i,v//8) for i,v in enumerate(diff) if v])
    # For p=z^i*T^(4*d)=A(z^2)+z*B(z^2), the dual polynomial is
    # -2A(z)+(z-1)B(z). Compute the linear operator from polynomial
    # coefficients, without a state-based recurrence or modulo indexing.
    def dual(i,d):
        p=[0]*i+power(4*d)
        w=[0]*16
        for j,c in enumerate(p):
            if j%2:
                w[j//2+1]+=c
                w[j//2]-=c
            else: w[j//2]-=2*c
        return w
    maxidx=max(k for i in range(16) for d in (0,1) for k,a in enumerate(dual(i,d)) if a)
    assert maxidx==14
    for s,(row,children,outputs,mark) in enumerate(rows):
        n=reps[s]
        assert mark==(n & (n+1)==0)
        for d,t in enumerate(children):
            found=[sum(x*y for x,y in zip(dual(i,d),row))%8 for i in range(16)]
            assert found==vectors[t]==direct(2*n+d)
            assert (t==0)==(s==0 and d==0)
            assert rows[t][3]==(mark if d else int(s==0))
        for j in range(4):
            k=4*n+j
            v=[]
            for i in range(4):
                e=exact[k]
                a,b=divmod(e[i+3]-2*e[i+2]+e[i+1],2)
                assert b==0 and a%4==outputs[i][j]
                v.append(a)
            delta=(k==0)
            marker=(k & (k+1)==0)
            assert v[0]%2==delta and v[1]%2==v[2]%2==(marker+delta)%2
            assert (v[3]-v[2])%4==0 and (k%2 or v[2]%4==2*delta)
        print('state',s,'least n',n,'children',*children,'all 16 output digits PASS')
    print('18 edges, 288 transition coordinates, 144 outputs, 9 markers. Largest dual index',maxidx)
    for n in range(m+1):
        assert rows[hits[n]][3]==(n & (n+1)==0)
        if n: assert rows[hits[n//2]][1][n%2]==hits[n]

def local_arithmetic():
    # Compute the corner adjugate independently. Test all residue lifts of
    # (u,v) for C, of V(p^2) and V(zp^2), and of the small matrices.
    a,b,c=-2,-3,4
    inv=pow(a*c-b*b,-1,8)
    mat=[[inv*c%8,-inv*b%8],[-inv*b%8,inv*a%8]]
    assert mat==[[4,5],[5,2]]
    def form(x,y): return sum(x[i]*mat[i][j]*y[j] for i,j in product(range(2),repeat=2))
    ns=0
    for u,v in product(range(8),repeat=2):
        x,y=(-u,v),(v,-u-2*v)
        for h in (1,3,5,7): assert (-2*h-2*form(x,x))%4==2
        if (u-v)%2==0:continue
        for h,k in product(range(8),repeat=2):
            if (h-2*u)%4 or (h-k)%4:continue
            assert (-2*h-2*form(x,x))%8==4 and (k-h-2*form(x,y))%4==2
            ns+=1
    evens=range(0,8,2)
    count=0
    for b,c,d,e,f in product((2,6),evens,evens,range(1,8,2),evens):
        x=[[4,b,c],[b,d,e],[c,e,f]]
        assert all(via_subsets([r[:j] for r in x[:j]])%8==4 for j in (1,2,3))
        count+=1
    print('Corner inverse',mat,'C lifts',ns,'3x3 matrices and their prefixes',count,'PASS')

if __name__=='__main__':
    certificate()
    local_arithmetic()
    determinants()
    print('PASS')
