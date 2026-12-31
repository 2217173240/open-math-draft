"""Han D1 referee check. Python 3.9+, standard library. Run without -O.
No solver code, block basis, moments, or conjectured recurrence is used.
"""
from collections import defaultdict, Counter
from itertools import product
from random import Random

BASE={0:1,2:-3,3:4}
E=(2,3,0,1,2,1,0,3)

def translate(delta):
    return {i:BASE.get(i,0)+delta.get(i,0) for i in sorted(set(BASE)|set(delta))}

def coefficient(poly,n):
    # Sum weights of digit choices sum d_i 2^i = n. A carry after
    # bit_length(n) cannot be consumed by any higher nonnegative degrees.
    assert n>=0 and poly[0]==1
    states={0:1}
    for bit in range(n.bit_length()):
        nxt=defaultdict(int)
        for c,w in states.items():
            for degree,a in poly.items():
                if not a or c+degree > n>>bit: continue
                t=c+degree-((n>>bit)&1)
                if t%2==0: nxt[t//2]+=w*a
        states=nxt
    return states.get(0,0)

def leibniz(mom,n):
    # Sum signed permutations using the subset of columns already assigned.
    dp={0:1}
    for i in range(n):
        nxt=defaultdict(int)
        for mask,w in dp.items():
            for j in range(n):
                if mask>>j&1: continue
                signed=-w if bin(mask>>(j+1)).count("1")%2 else w
                nxt[mask | (1<<j)]+=signed*mom[i+j]
        dp=nxt
    return dp[(1<<n)-1]

def modular(mom,n,q):
    # Work directly on the unscaled Hankel matrix. Factor only a common
    # power of two in the current active column, on integer representatives.
    # Keep that power in det, so the representative choice is immaterial.
    m=[[mom[i+j]%q for j in range(n)] for i in range(n)]
    det=1
    for k in range(n):
        power,i=min(((m[i][k]&-m[i][k]) or q,i) for i in range(k,n))
        if power==q: return 0
        if i!=k:
            m[i],m[k]=m[k],m[i]
            det=-det
        row=m[k]
        det=det*row[k]%q
        recip=pow(row[k]//power,-1,q)
        for other in m[k+1:]:
            a=(other[k]//power)*recip%q
            if a:
                for j in range(k+1,n):
                    other[j]=(other[j]-a*row[j])%q
    return det%q

def order(z):
    if not z: return None
    k=0
    while z%2==0:
        k+=1
        z//=2
    return k

def main():
    assert __debug__
    exact=Counter()
    modular_only=Counter()
    def test(poly,top,extra):
        assert poly[0]==1 and poly.get(1,0)==0
        assert all((poly.get(i,0)-BASE.get(i,0))%64==0 for i in set(poly)|set(BASE))
        g=[coefficient(poly,i) for i in range(2*max([top]+extra))]
        f=g[1:]
        assert g[0]==1 and f[0]==0
        assert leibniz(f,2)==-poly[2]**2
        for n in list(range(top+1))+extra:
            q=1<<(2*n+9)
            det=modular(f,n,q)
            if n<=top:
                full=leibniz(f,n)
                assert full%q==det
                assert (full==0)==(n==1)
                if n==0: assert full==1
            if n>=2:
                assert det and order(det)==2*n-4+E[n%8],(n,det,poly)
            (exact if n<=top else modular_only)[n]+=1
    # All choices of three signed digits in five independent perturbations.
    for v in product((-64,0,64),repeat=5):
        test(translate(dict(zip([2,3,4,7,13],v))),9,[])
    # Both sides of powers of two, dense positive/negative and sparse lifts.
    rng=Random(202612300428)
    tests=[BASE,
           translate({2:64*(10**50+3),3:-64*(10**32+1),13:64,127:-64,257:64,10**6:-64}),
           translate({i:64*rng.randint(-2**19,2**19) for i in range(2,83)}),
           translate({i:64*(-1)**i for i in range(4,70)})]
    for index,p in enumerate(tests):
        extra=list(range(12,34))+[39,40,41,47,48,49,62,63,64,65,66,70,71,72,73,74,95,96,97]
        if index==0: extra+=list(range(119,131))+[191,192,193,255,256,257]
        if index==1: extra+=[126,127,128,129,130,131]
        test(p,11,extra)
    g=[coefficient(BASE,i) for i in range(25)]
    assert g[:8]==[1,0,-3,4,-3,0,13,-12]
    h=[leibniz(g[1:],n) for n in range(12)]
    print('Base g[0..15]',g[:16])
    print('Base H[0..11]',h)
    print('Base valuations',list(map(order,h)))
    print('Admissible tests including repeated base:',sum(exact.values()),'full integer determinants cross-checked modulo 2^(2n+9),',sum(modular_only.values()),'additional residues')
    print('Exact orders/counts',sorted(exact.items()))
    print('Additional orders/counts',sorted(modular_only.items()))
    # A high term exactly at the last coefficient of H7 affects one cell.
    for delta in (32,-32,64,-64):
        p=translate({13:delta})
        f=[coefficient(p,i) for i in range(1,14)]
        x=leibniz(f,7)
        assert x==h[7]+delta*h[6]
        print('Add',delta,'x^13: H7',x,'valuation',order(x),'required',13)
        assert (order(x)==13)==(delta%64==0)
    for c in (-64,64):
        p=translate({1:c})
        x=leibniz([coefficient(p,1)],1)
        print('Linear coefficient',c,'gives H1',x)
        assert x==c
    print('Other shifts at n=1: H1(G), H1(xG), H1((G-1)/x) =',g[0],0,g[1])
    print('At n=2 the same orders give',leibniz(g,2),leibniz([0]+g,2),h[2])
    assert leibniz(g,2)==-3 and leibniz([0]+g,2)==-1 and h[2]==-9
    # Merely evaluating on integer residues does not specify polynomial reduction.
    # 32 x^12(x-1) vanishes at every integer modulo 64.
    for k in range(2,14):
        alt=translate({k:-32,k+1:32})
        assert all((32*(x-1)*x**k)%64==0 for x in range(64))
        a=leibniz([coefficient(alt,i) for i in range(1,14)],7)
        if order(a)!=13:
            print('Pointwise-only agreement: add 32 x^%d (x-1), H7 %d, valuation %s'%(k,a,order(a)))
            break
    else: raise AssertionError('no pointwise witness')
    print('PASS')
if __name__=='__main__':
    main()
