"""Independent integer audit of Han 2.2. Python 3.9+, no solver files or packages.
Cost is dominated by exact big integer arithmetic. Run python3 -B independent.py.
"""
from itertools import permutations, product
from math import comb, prod
from random import Random

if not __debug__:
    raise SystemExit("Run without -O")
E = (3,3,3,2,0,0,1,1,0,0,2,3)
BASE = {0:1,1:8,2:2,4:-1}

def times_factors(poly, top, base=2):
    """Multiply ordinary polynomials, cutting off at x^(top+1) after each factor."""
    assert poly[0] == 1
    a = [1] + [0]*top
    d = 1
    while d <= top:
        b = a.copy()
        for k, c in poly.items():
            if k and c and k*d <= top:
                for j in range(top+1-k*d):
                    b[j+k*d] += c*a[j]
        a, d = b, d*base
    return a

def order2(n):
    if not n: return float("inf")
    n = abs(n)
    count = 0
    while n % 2 == 0:
        n //= 2
        count += 1
    return count

def leibniz(g, n):
    return sum((-1)**sum(x>y for i,x in enumerate(pi) for y in pi[i+1:]) *
               prod(g[i+j] for i,j in enumerate(pi)) for pi in permutations(range(n)))

def determinants(g, bound):
    """Generate integer polynomials P_k using a three-term update, independently certify
    EACH polynomial before using it. P_k has leading coefficient H_k and annihilates
    1,x,...,x^(k-1). Replace the last column in the (k+1)-matrix by P_k, then expand
    on that column. H_k is nonzero, hence H_(k+1) = sum_i P_k[i]*g[k+i].
    No positivity is assumed. Exact division and orthogonality are checked at runtime.
    """
    old, p, det = [], [1], 1
    for k in range(bound):
        def pairing(j):
            return sum(a*g[i+j] for i,a in enumerate(p))
        assert len(p)==k+1 and p[k]==det!=0
        assert all(pairing(j)==0 for j in range(k))
        nxt = pairing(k)
        yield nxt
        if not nxt or k+1==bound: return
        mix = det*pairing(k+1) + nxt*(p[k-1] if k else 0)
        new = []
        for i in range(k+2):
            val = (nxt*det*p[i-1] if i else 0) - (mix*p[i] if i<=k else 0)
            if i<k: val -= nxt*nxt*old[i]
            q,r = divmod(val,det*det)
            assert r==0
            new.append(q)
        old,p,det = p,new,nxt

def lift(delta, scale=16):
    assert 0 not in delta
    a = dict(BASE)
    for i,x in delta.items():
        a[i] = a.get(i,0) + scale*x
    return {k:v for k,v in a.items() if v}

def sequences(g):
    m = [0]+g[0::2]
    deltas = [a-2*b+c for a,b,c in zip(m,m[1:],m[2:])]
    assert all(v%2==0 for v in deltas)
    return m,[v//2 for v in deltas]

def state_check(poly):
    # Direct binomial expansion of Z^(2m) = Y^(4m) (1+Y)^(2m), including large carries.
    indices = list(range(257)) + [511,512,513,1023,1024,1025]
    g = times_factors(poly,12*max(indices)+20)
    m,n = sequences(g)
    template = (0,1,2,1,0,-1,2,0,-1,2,0,0)
    for k in indices:
        coeff = [1]
        for j in range(1,2*k+1): coeff.append(coeff[-1]*(2*k+1-j)//j)
        col = tuple(sum(v*seq[4*k+j+t] for j,v in enumerate(coeff))%4
                    for seq,width in ((m,7),(n,5)) for t in range(width))
        assert col == tuple((x*2**bin(k).count("1"))%4 for x in template), (k,col)
    # Independently test both linear transitions on the four possible scalars.
    for amp in range(4):
        b,d = [amp*x for x in template[:7]],[amp*x for x in template[7:]]
        def dec(t,level):
            i,odd = divmod(t,2)
            if not odd: return 2*b[i]
            return d[i]-b[i+1]-b[i] if level else b[i+1]-b[i]
        for bit in (0,1):
            col = [sum(comb(2*bit,j)*dec(i+4*bit+j,level) for j in range(2*bit+1))%4
                   for level,width in enumerate((7,5)) for i in range(width)]
            assert col==[amp*(1+bit)*x%4 for x in template]
    return len(indices)

def add(*ps):
    out = {}
    for p in ps:
        for i,a in p.items(): out[i]=out.get(i,0)+a
    return {i:a for i,a in out.items() if a}

def shift(p, s, scale=1):
    return {i+s:scale*v for i,v in p.items()}

def cheb(j):
    """Closed binomial coefficients for u_j(Y^2(1+Y))."""
    terms = []
    for h in range((j-1)//2+1):
        k = j-1-2*h
        coeff = (-1)**h*comb(j-1-h,h)
        terms.append({2*k+l:coeff*comb(k,l) for l in range(k+1)})
    return add(*terms)

def basis(idx, nseq):
    if idx<4: return {idx:1}
    group,rem = divmod(idx-4,12)
    part,r = divmod(rem,4)
    u,v = cheb(group),cheb(group+1)
    w = add(u,v)
    p = ((w,shift(v,1),shift(v,2)) if r else
         (add(w,shift(u,1)),add(w,shift(v,1)),shift(v,2)))[part]
    assert max(p)==3*group+part and p[max(p)]==1
    f = {4*k+r:a for k,a in p.items()}
    d,e = sum(nseq[k+1]*a for k,a in p.items()),sum(p.values())
    correction = ({},{1:d,3:e},{0:e,2:d},{1:e,3:d})[r]
    x = add(shift(f,4),shift(f,0,-1),shift(correction,0,-2))
    assert max(x)==idx and x[idx]==1
    return x

def rank_binary(rows):
    # Independent elementary row addition in F_2, integer bitsets for speed.
    pivots = {}
    for x in rows:
        while x:
            bit = x.bit_length()
            if bit not in pivots:
                pivots[bit]=x
                break
            x ^= pivots[bit]
    return len(pivots)

def gram_check(g,bound):
    _,nseq=sequences(g)
    polys=[basis(i,nseq) for i in range(bound)]
    gram=[[sum(a*b*g[i+j] for i,a in p.items() for j,b in q.items())
           for q in polys] for p in polys]
    assert all(gram[i][j]%4==0 for i in range(4,bound) if i%4 for j in range(4))
    for i in range(4,bound):
        for j in range(4,bound):
            k,l = (i-4)//12,(j-4)//12
            r,s = i%4,j%4
            a,b = (i-4)//4%3,(j-4)//4%3
            bit= k==l and ((r+s==0 and a==b) or (r+s==4 and (a,b) in ((0,0),(1,2),(2,1),(2,2))))
            assert gram[i][j]%4==2*bit
            if (i+j)%2: assert gram[i][j]%8==0
            if k==l and a==b==1 and r+s==4: assert gram[i][j]%8==4
        if (i-4)%12==1: assert gram[i][i]%8==4
        if (i-4)%12==5: assert gram[i][i]%16==8
    observed={}
    for n in range(4,bound+1):
        # Infer deficient rows from ACTUAL pairings in the prefix, without a partner map.
        deficient=[i for i in range(4,n) if all(a%4==0 for a in gram[i][4:n])]
        odd=[i for i in deficient if i%2]
        extra=odd if len(odd)==1 and gram[odd[0]][odd[0]]%8==0 else []
        key=(n-4)%12
        summary=([ (i-4)%12 for i in deficient ],[ (i-4)%12 for i in extra ])
        assert observed.setdefault(key,summary)==summary
        assert len(deficient)+len(extra)==E[n%12]
        normalized=[]
        for i in range(n):
            row=0
            for j in range(n):
                div=(1 if i<4 else 4 if i in deficient else 2)*(1+(j in extra))
                q,r=divmod(gram[i][j],div)
                assert not r,(i,j,n)
                row |= (q%2)<<j
            normalized.append(row)
        assert rank_binary(normalized)==n
        if extra:
            odd_tail=list(range(5,n,2))
            for i in odd_tail:
                assert (normalized[i]>>i)&1 == (i==extra[0])
                assert all((normalized[i]>>j)&1==0 for j in range(4,n,2))
                assert all((normalized[i]>>j)&1==(normalized[j]>>i)&1 for j in odd_tail)
    assert set(observed)==set(range(12))
    return observed

def main():
    rng=Random(4246422)
    cases=[("base",BASE,148),("minus8",lift({1:-1}),100),
           ("huge",lift({1:2**62+1,2:-2**50,3:-12345,4:2**18,18:-7}),40),
           ("edge",lift({195:-59,196:71,197:-113,198:37,199:7,4097:-1}),100),
           ("high",lift({7:-4,23:7,131:-23,250:13,521:-2}),148),
           ("dense",lift({k:rng.randrange(-71,72) for k in range(1,244)}),112)]
    for i,sign in enumerate(product((-1,1),repeat=4)):
        cases.append((f"sign-{i}",lift(dict(enumerate(sign,1))),28))
    for degree in (5,8,15,16,17,31,32,33,63,64,65,127,128,129):
        cases.append((f"deg-{degree}",lift({k:(-1)**k*(k*k+123) for k in range(1,degree+1)}),76))
    exact=direct=vector=prefix=0
    for name,p,bound in cases:
        assert p[0]==1 and all((p.get(i,0)-BASE.get(i,0))%16==0 for i in set(p)|set(BASE))
        g=times_factors(p,2*bound+8)
        det=list(determinants(g,bound))
        assert len(det)==bound
        assert [order2(z) for z in det[:3]]==[0,1,1]
        assert [max(0,n-4)+E[n%12] for n in (1,2,3)]==[3,3,2]
        for i,z in enumerate(det,1):
            assert z!=0 and order2(z)==i-4+E[i%12],(name,i,z)
            if i<=6:
                assert leibniz(g,i)==z
                direct+=1
            exact+=1
        assert [order2(det[n-1])-n+4 for n in range(12,24)]==list(E)
        if name=="base":
            print("base H_1,H_2,H_3",det[:3],"excess by n mod 12",E,flush=True)
            assert det[:3]==[1,-54,3794]
            assert [order2(leibniz(g[1:],1)),order2(leibniz([0]+g,1))]==[3,float("inf")]
            base3=times_factors(p,8,3)
            assert [order2(leibniz(base3,i)) for i in range(1,6)]==[0,1,1,0,0]
            assert leibniz(base3,5)==843449187 and order2(det[4])==1
            # Before (17), the value quoted for the raw pairing is a residue.
            # At Q_0 = Y, r+s=4, the actual J_4 and its representative may differ.
            _,ns=sequences(g)
            raw,rep=g[20]-2*g[16]+g[12],2*(ns[4]-ns[3])
            assert raw!=rep and (raw-rep)%16==0 and rep%8==0
            print("raw pairing before (17), representative, difference",raw,rep,raw-rep)
            ref=g
        if name=="edge":
            assert g[:195]==ref[:195] and g[195]!=ref[195]
        if name in ("base","minus8","high","dense"):
            vector+=state_check(p)
            trace=gram_check(g,bound)
            prefix+=bound-3
            if name=="base":
                print("k -> measured deficient offsets and extra columns",trace,flush=True)
            print(name,"degree",max(p),"all orders through",bound,"full vectors and Gram checks passed",flush=True)
    # Modulo 8 permits removal of 8*x. Stop and report its first discrepancy.
    for tag,p in [("mod8",lift({1:-1},8)),("wrong sign",{**BASE,4:1})]:
        for n,z in enumerate(determinants(times_factors(p,128),60),1):
            if order2(z)!=n-4+E[n%12]:
                print(tag,"first mismatch n, determinant, valuation, proposed",n,z,order2(z),n-4+E[n%12])
                break
        else: raise AssertionError("negative control failed")
    print("PASS",len(cases),"polynomials",exact,"exact determinants",direct,"Leibniz checks",
          vector,"complete 12-vectors",prefix,"normalized full-rank prefixes")

if __name__=="__main__":
    main()
