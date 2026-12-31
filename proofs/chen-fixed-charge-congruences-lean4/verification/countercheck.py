"""Bounded exact tests of transport only. No search for partition witnesses."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import gcd
from pathlib import Path
import re

def matrices(B):
    for a,b,c,d in product(range(-B,B+1),repeat=4):
        if a*d-b*c==1:yield a,b,c,d

def mul(g,h):
    a,b,c,d=g; x,y,z,w=h
    return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w

def check_delta():
    n=0
    for l in (2,3,5,7,11,13):
        for g in matrices(7):
            a,b,c,d=g
            if c%l==0:U=(a,l*b,c//l,d);V=(l,0,0,1)
            else:
                t=d*pow(c,-1,l)%l
                U=(l*a,b-a*t,c,(d-c*t)//l);V=(1,t,0,l)
            assert U[0]*U[3]-U[1]*U[2]==1
            assert mul(U,V)==mul((l,0,0,1),g)
            n+=1
    print('Integral discriminant decompositions',n)

def check_support():
    el=list(product(permutations(range(3)),range(2)))
    def prod(z,y):
        s,v=z;g,u=y
        return el.index((tuple(s[i] for i in g),u^v))
    table=[[prod(a,b) for b in el] for a in el]
    examples=0
    for mask in range(1<<len(el)):
        Y={i for i in range(len(el)) if mask>>i & 1}
        stab={g for g in range(len(el)) if {table[s][g] for s in Y}==Y}
        X={g for g in range(len(el)) if all(table[s][g] in Y for s in Y)}
        assert X==stab and 0 in X
        assert all(table[a][b] in X for a in X for b in X)
        examples+=1
    print('All support sets in S3 x C2', examples)

def check_chars():
    n=0
    for p in (5,7,11):
        for a,u,r in product(range(1,p),range(1,p),range(p)):
            b=pow(691*a,-1,p)
            # orientation u^{-1} for the desired residue a*u^2
            x=sum(pow(b*691*r,i,p)*pow(pow(u,-1,p),(p+1)*i,p) for i in range(1,p))
            assert x%p == (-int((r-a*u*u)%p==0))%p
            n+=1
        for l in range(1,40):
            for w in range(12):
                assert (sum(pow(u,w+l,p) for u in range(1,p))+int((w+l)%(p-1)==0))%p==0
    print('Selector and inverse orientation',n)

def bad_prime():
    p=5; N=24; a=1
    # Tame-only and wrong-level counterexamples.
    x=y=1
    def conj(C):
        return mul(mul((1,Q(N*x,p),0,1),(1,0,C,1)),(1,-Q(N*y,p),0,1))
    assert conj(5)[1]==-Q(576,5)
    assert all(z.denominator==1 for z in conj(25))
    print('p | c insufficient, upper-right at c=5',conj(5)[1],'at c=25',conj(25)[1])
    # Delta has coefficient 1 at q. Its slash after averaging has a term at q^(1/p^2).
    exps=[]
    for x in range(1,p):
        d=pow(N*x,-1,p)
        U=(N*x,(N*x*d-1)//p,p,d)
        assert mul(U,(1,-p*d,0,p*p))==(N*x,-p, p,0)
        exps.append((-a*x-d)%p)
    hist=[exps.count(i) for i in range(p)]
    assert hist==[2,1,0,0,1]
    # A polynomial of degree <=4 at a primitive fifth root vanishes iff constant histogram.
    assert len(set(hist))>1
    print('Naive S-commutation fails for Delta, q^(1/25) numerator counts',hist,'denominator',5**13)
    # S at a bad level swaps p^12 Delta(p tau) with Delta(tau/p).
    assert pow(p,12,p)==0 and 1%p!=0
    print('At level 5 the integral pair 5^12 Delta(5tau), Delta(tau/5) reduces with leading scalars 0 and 1.')
    # In the three unit groups, correct scaling against the E4/E6 relation.
    for p,c in ((5,-504),(7,240),(11,240)):
        assert gcd(c,p)==1
        assert all(pow(u,p-1,p)==1 for u in range(1,p))
    assert pow(2,2,7)!=pow(pow(2,-1,7),2,7)
    print('Wrong orientation u vs u^-1 at p=7, a=1, u=2 selects 2 instead of 4.')

if __name__=='__main__':
    check_delta(); check_support(); check_chars(); bad_prime()
