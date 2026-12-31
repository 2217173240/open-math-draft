"""Independent exact tests for Guo-Niu Han 2612.42464v1, Conjecture 2.10.

Python >=3.8, standard library. Run with python3 -B exact_check.py.
No package code, moments of a reciprocal series, or precomputed determinants.
Han's public table, if present, is data only. It is never evaluated as code.
"""
from itertools import product
from pathlib import Path
from collections import Counter
import re

if not __debug__:
    raise RuntimeError("use an interpreter without -O")
rho0 = (1, -1, 4, 0, -2, -2)
excess = (0, 1, 0, 0, 1, 2, 1, 0)
totals = Counter()
def valid(a):
    return a[0]==1 and len(a)>=6 and all((c-(rho0[i] if i<6 else 0))%8==0 for i,c in enumerate(a))

def packed(a,count,base=2):
    # Exact Kronecker substitution. Every retained coefficient is bounded
    # in absolute value by ||a||_1^number_of_factors. A radix more than
    # twice this large permits signed digit extraction without ambiguity.
    assert a[0]==1
    powers, step = [],1
    while step < count:
        powers.append(step)
        step *= base
    width = 1+(sum(map(abs,a))**len(powers)).bit_length()
    mask,radix = (1<<(width*count))-1, 1<<width
    v = 1
    for step in powers:
        v = (v*sum(a[j]<<(width*step*j) for j in range(min(len(a),1+(count-1)//step)))) & mask
    ans = []
    for _ in range(count):
        c = v & (radix-1)
        if 2*c>=radix:
            c -= radix
        ans.append(c)
        v = (v-c)>>width
    return ans

def digit_coefficient(a,m):
    # Weight digits j_k by a[j_k], enforce sum j_k 2^k = m one bit at a time.
    carry = {0:1}
    while m:
        nxt = Counter()
        for c,val in carry.items():
            for j,x in enumerate(a[:m+1]):
                if x and j+c<=m and (j+c-m)%2==0:
                    nxt[(j+c)//2] += val*x
        m //= 2
        carry = nxt
    return carry.get(0,0)

def minor(f,n):
    # Signed subset expansion along successive rows of the original matrix.
    # Appending column j adds one inversion per larger previously-used column.
    dp = {0:1}
    for i in range(n):
        layer = Counter()
        for columns,det in dp.items():
            for j in range(n):
                if not (columns>>j)&1:
                    sign = -1 if bin(columns>>(j+1)).count("1")%2 else 1
                    layer[columns | 1<<j] += sign*f[i+j]*det
        dp = layer
    return dp[(1<<n)-1]

def layers(f,n,bits=5):
    # Unit row/column elimination on the ORIGINAL Hankel matrix mod 2^bits.
    # No odd pivot left? All entries are even. Dividing the ENTIRE active
    # r-by-r block by 2 consumes one bit of entry precision and contributes
    # r to v2(det). An empty active matrix proves the valuation is exact.
    mod = 1<<bits
    a = [[x%mod for x in f[i:i+n]] for i in range(n)]
    levels = []
    while a:
        pivot = next(((i,j) for i,row in enumerate(a) for j,x in enumerate(row) if x&1),None)
        if pivot is None:
            levels.append(len(a))
            mod //= 2
            if mod==1:
                raise ArithmeticError("insufficient precision")
            a = [[x//2 for x in row] for row in a]
            continue
        i,j = pivot
        line = a.pop(i)
        inv = pow(line.pop(j),-1,mod)
        for k,row in enumerate(a):
            mult = (row.pop(j)*inv)%mod
            if mult:
                a[k] = [(x-mult*y)%mod for x,y in zip(row,line)]
    return levels

def v2(d):
    return (abs(d)&-abs(d)).bit_length()-1 if d else "infinite"

def test(a,sizes,dpmax=7):
    assert valid(a)
    g = packed(a,2*max(sizes)-2)
    assert g[0]==1 and all(x&1 for x in g)
    for m in sorted({0,1,2,3,4,5,7,8,9,11,len(g)-1}):
        if m<len(g):
            assert g[m] == digit_coefficient(a,m)
    f = [0]+g
    assert minor(f,1)==0 and minor(f,2)==-1
    for n in sizes:
        seq = layers(f,n)
        want = n-2+excess[n%8]
        assert sum(seq)==want,(a,n,seq,want)
        assert seq==[r for r in [n-2,excess[n%8]] if r],(a,n,seq)
        totals["original_orders"] += 1
        totals["residue_"+str(n%8)] += 1
        if n<=dpmax:
            assert v2(minor(f,n))==want,(a,n)
            totals["signed_exact_determinants"] += 1

def table():
    # The empirical "E.2" grouping in Han's output is broader than conj:E1.
    f = Path(__file__).resolve().parent/"priority"/"opencasesb2.txt"
    if not f.exists():
        raise FileNotFoundError("download GuoniuHan/mahlerhankel opencasesb2.txt into priority/")
    lines = f.read_text().split("--- E.2   (72 rho)")[1].split("--- E.3 ")[0].splitlines()
    rows = []
    for line in lines:
        if not line.startswith("1 "):
            continue
        a = [1]*1+[0]*5
        for term in line[1:].strip().replace("- ","-").replace("+ ","+").split():
            hit = re.fullmatch(r"([+-])(\d*)x(?:\^([2-5]))?",term)
            assert hit,term
            a[int(hit[3] or "1")] += (1 if hit[1]=="+" else -1)*int(hit[2] or "1")
        rows.append(tuple(a))
    assert len(set(rows))==len(rows)==72 and rho0 in rows
    print("Author's empirical table E.2, lifts within 2.10",sum(map(valid,rows)),"of",len(rows))
    print("mod-8 classes",sorted(Counter(tuple(c%8 for c in a) for a in rows).items()))
    for a in rows:
        if valid(a):
            test(a,range(2,26))

def controls():
    g = packed(rho0,40)
    f = [0]+g
    print("Representative H_1 through H_12",[minor(f,n) for n in range(1,13)])
    print("Representative v2 for n = 2..17",[sum(layers(f,n)) for n in range(2,18)])
    assert [sum(layers(f,n)) for n in range(2,18)] == [0,1,3,5,5,5,6,8,8,9,11,13,13,13,14,16]
    print("2-adic layers at n = 2, 4, 5, 6, 13, 17",[(n,layers(f,n)) for n in (2,4,5,6,13,17)])
    def discriminate(label,series,offset=0):
        for n in range(2,12):
            d = minor(series,n)
            expected = n-2+excess[(n+offset)%8]
            if v2(d)!=expected:
                print(label,"first mismatch n",n,"det",d,"v2",v2(d),"expected",expected)
                return
        raise AssertionError(label)
    discriminate("unshifted G",g)
    discriminate("forward (G-1)/x",g[1:])
    discriminate("base 3",[0]+packed(rho0,40,3))
    discriminate("index m instead of n",f,-2)
    discriminate("one-based period",f,-1)
    discriminate("Stern-class representative",[0]+packed((1,1,1),40))
    discriminate("conj:E2 representative",[0]+packed((1,3,9),40))
    for j in range(1,8):
        a = list(rho0)+[0,0]
        a[j] += 4
        assert not valid(a)
        s = [0]+packed(a,40)
        if any(v2(minor(s,n))!=n-2+excess[n%8] for n in range(2,9)):
            discriminate("weaken modulus to 4, add 4x^"+str(j),s)
            break
    else:
        raise AssertionError("no mod-4 discriminator")

if __name__=="__main__":
    controls()
    table()
    for delta in product((-8,0,8),repeat=6):
        a = (1,)+tuple(x+y for x,y in zip(rho0[1:]+(0,),delta))
        test(a,range(2,14))
    print("Signed grid 3^6 x orders 2..13 passed")
    test(rho0,range(2,74),dpmax=12)
    # Include 2^k-1, 2^k, 2^k+1 and test where x^d first enters the
    # bottom-right entry (d=2n-3). The sparse degree-10007 tail is unseen.
    for d in [29,31,32,33,63,64,65,127,128,129,257]:
        a = list(rho0)+[0]*(d-5)
        a[d] = -8*(d**3+1)
        a[3] = 8*(2**61+17)
        h = (d+4)//2
        test(a,sorted(set([h-1,h,h+1,8*(h//8)+5,8*(h//8)+9])))
    a = list(rho0)+[8*((-1)**i)*(i**3+1) for i in range(6,160)]
    test(a,[2,3,4,5,6,7,8,9,13,16,17,77,80,81,85,125,127,128,129,133,157])
    test(rho0+(0,)*10001+(-8,),[127,128,129,253,255,256,257,261])
    print("Boundary lifts, alternating dense degree 159, remote tail degree 10007 passed")
    print("All exact checks",dict(sorted(totals.items())))
    print("PASS")
