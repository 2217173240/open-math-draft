#!/usr/bin/env python3
"""Exact closed-form evaluation and reproducible finite check. Python 3.9 or newer."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
from sys import argv

EXCEPTIONS = {6: (3,3,4), 7: (3,5,5,5), **{j: (3,3,4,7) for j in range(12,16)}}

def template(n):
    if n < 1:
        raise ValueError("The window must be positive")
    k = n.bit_length()-1
    b = 1 << k
    if 2*n < 3*b:
        return tuple((1<<j)+1 for j in range(k))
    return tuple((1<<j)+1 for j in range(k-1))+(b+1,b+1)

def weight(a,L=1):
    return sum((Q(1,L*(p-1)+1) for p in a),Q(0))

def maximizer(n,L=1):
    if L<1:
        raise ValueError("The scale must be positive")
    if L==1 and n in EXCEPTIONS:
        return EXCEPTIONS[n]
    return template(n)

def delta(n,L=1):
    return weight(maximizer(n,L),L)

# Stand-alone search. A bit marks a slot not used yet by the greedy prefix.
def put(mask,p):
    rest = mask
    while rest:
        i = rest & -rest
        mask ^= i
        rest &= -(i<<p)
    return mask

def covers(a,n):
    # A state is a tuple of the next free times of the labels.
    # Try allocating the shortest available period first, allowing an increasing
    # number of deviations. The last budget permits every word of length n.
    def extend(t,free,b):
        if t==n:
            return True
        last = None
        for i,p in enumerate(a):
            if free[i]>t or p==last:
                continue
            cost = int(last is not None)
            if cost>b:
                break
            if extend(t+1,free[:i]+(t+p,)+free[i+1:],b-cost):
                return True
            last = p
        return False
    return any(extend(0,(0,)*len(a),b) for b in (1,2,4,8,n))

def search(n):
    unit = lcm(*range(1,n+1))
    target = weight(template(n))*unit
    assert target.denominator==1
    target = int(target)
    out = []
    nodes = checks = 0
    def visit(a,m,d,r):
        nonlocal nodes,checks
        nodes += 1
        g = bin(r).count("1")
        if g==0:
            return
        if d>target:
            checks += 1
            if covers(a,n):
                return
            out.append(a)
        if g==1:
            return
        for p in range(m,n+1):
            if d+(g-1)*(unit//p)<=target:
                break
            visit(a+(p,),p,d+unit//p,put(r,p))
    visit((),3,0,(1<<n)-1)
    return out,nodes,checks

def check():
    # Compare the independent C++ traversal when its log is supplied.
    cpp=Path(__file__).with_name("residues.log")
    rows=cpp.read_text().splitlines() if cpp.exists() else []
    totals=[0,0,0]
    print("N   prefixes  full-tests  maximum    better minimum-three lists than template")
    for n in range(1,32):
        a=template(n)
        slope=sum((Q(2*(3-p),p*p) for p in a),Q())
        assert slope>=0
        if n>=4:
            assert a==(2,)+tuple(2*p-1 for p in template(n//2))
        out,nodes,checks=search(n)
        if rows and n>=2:
            witness=[tuple(map(int,r.split()[2:])) for r in rows if r.startswith(f'candidate {n} ')]
            assert out==witness
        assert max([weight(a)]+[weight(b) for b in out])==delta(n)
        assert maximizer(n) in [a]+out
        # By the tangent bound with (L-1)/(L+1) >= 1/3, this handles every
        # integer L >= 2, except for the single polynomial comparison below.
        for b in out:
            if b==(3,5,5,5):
                assert n==7 and a==(2,5,5)
                # Numerator of W_L(a)-W_L(b) after clearing the three factors
                # (L+1)(2L+1)(4L+1), at L=x+2, is 2x^2+6x+3.
                assert all((weight(a,x+2)-weight(b,x+2))*(x+3)*(2*x+5)*(4*x+9)
                           ==2*x*x+6*x+3 for x in (0,1,2))
            else:
                assert 3*weight(b)<3*weight(a)+slope/3
        print(f"{n:2} {nodes:9} {checks:11}   {str(delta(n)):>8}    {out}")
        totals=[p+q for p,q in zip(totals,(nodes,checks,len(out)))]
    print("Total prefixes, full tests and successful improvements:",*totals)
    C=Q(30221,24480)
    for k,z,j in [(5,63,8),(6,127,1),(7,1,0)]:
        gain=weight(tuple(2**i+1 for i in range(k)))+sum(Q(1,2**i*z+1) for i in range(j))-C
        assert gain>0
        print(f"Strict rational margin for k={k}: {gain}")
    for n in [32,47,48,63,64,65,127,128,129,1000,10**30]:
        for L in [1,2,3,5,512]:
            assert delta(n,L)==Q(1,L+1)+delta(n//2,2*L)
    print("All finite checks passed.")

if __name__=='__main__':
    if argv[1:]==['--check']:
        check()
    elif len(argv) in (2,3):
        n=int(argv[1])
        L=int(argv[2]) if len(argv)==3 else 1
        print(f"Delta_{L}({n}) = {delta(n,L)}")
        print("Maximizing periods:",maximizer(n,L))
    else:
        raise SystemExit("Usage: ./evaluate.py N [L] or ./evaluate.py --check")
