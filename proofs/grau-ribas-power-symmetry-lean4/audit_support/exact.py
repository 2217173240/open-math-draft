"""Independent direct multiplication-table search, pure Python 3. No Lean, word rewriting, or downloads.
0 labels zero. A finite state's return proves periodicity, so all positive exponents are tested.
"""
from itertools import product
from collections import Counter

def matrixmul(a,b,n):
    # Binary matrices, bit n*i+j gives position (i,j).
    result=0
    for i,j in product(range(n),repeat=2):
        value=sum(((a>>(n*i+l))&1)*((b>>(n*l+j))&1) for l in range(n))%2
        result|=value<<(n*i+j)
    return result

def quaternion():
    # F2[Q8]. Basis: 1,i,j,k,-1,-i,-j,-k. Each mask encodes a coefficient vector.
    def q(a,b):
        u,v=a%4,b%4
        neg=int(u and v and (u==v or (u,v) in [(2,1),(3,2),(1,3)]))
        return (a^b)^(neg*4)
    single=[[1<<q(i,j) for j in range(8)] for i in range(8)]
    T=[[0]*256 for _ in range(256)]
    for i in range(8):
        for b in range(1,256):
            bit=b&-b
            T[1<<i][b]=T[1<<i][b^bit]^single[i][bit.bit_length()-1]
    for a in range(1,256):
        bit=a&-a
        if bit!=a:T[a]=[u^v for u,v in zip(T[bit],T[a^bit])]
    for a in range(256):
        for b in range(8):
            for c in range(8):
                assert T[a][(1<<b)^(1<<c)]==T[a][1<<b]^T[a][1<<c]
                assert T[(1<<b)^(1<<c)][a]==T[1<<b][a]^T[1<<c][a]
    return T,1

def boundary(m,gaps):
    # Independent controls for whether either test can simply be omitted in monoids.
    # Rees quotient up to degree m+2. Collapse surviving top words to one symbol !,
    # kill the rotations of x^(m-j) y x^j z for j in gaps, and all longer words.
    # All nonempty contexts of any top word vanish, so this is a congruence.
    d=m+2
    kill=set()
    for j in gaps:
        word='x'*(m-j)+'y'+'x'*j+'z'
        kill.update(word[i:]+word[:i] for i in range(d))
    words=['#','']+[''.join(t) for i in range(1,d) for t in product('xyz',repeat=i)]+['!']
    def op(a,b):
        if not a or not b:return a+b
        if a in ('#','!') or b in ('#','!'):return '#'
        w=a+b
        if len(w)>d or w in kill:return '#'
        return '!' if len(w)==d else w
    idx={w:i for i,w in enumerate(words)}
    return [[idx[op(a,b)] for b in words] for a in words],1

def associative(T):
    # Comparing whole rows tests every triple including zero and the identity.
    return all(T[v]==[row[z] for z in T[y]] for row in T for y,v in enumerate(row))

def classify(T,e,verbose=None):
    n=len(T); I=range(n)
    assert all(T[0][i]==T[i][0]==0 and T[e][i]==T[i][e]==i for i in I)
    assert associative(T)
    rev=all(bool(T[x][y])==bool(T[y][x]) for x in I for y in I)
    # Bad leading factors s found from s*(bc)=0 and s*(cb)!=0. No substitutions.
    bad={}
    pairs={}
    for b in I:
        for c in I:
            pairs[(T[b][c],T[c][b])]=(b,c)
    for s in I:
        for u,v in pairs:
            if not T[s][u] and T[s][v]:
                bad[s]=pairs[u,v]
                break
    # Whole power vectors, starting at exponent 1. Iterate to an exact repeat.
    V=tuple(I);states={};fails={}
    while V not in states:
        m=len(states)+1
        states[V]=m
        for a,v in enumerate(V):
            if v in bad:
                b,c=bad[v]
                assert T[T[v][b]][c]==0 and T[T[v][c]][b]!=0
                fails[m]=(a,b,c)
                break
        V=tuple(T[v][a] for a,v in enumerate(V))
    first=states[V]; period=len(states)+1-first
    def representative(k):return k if k<first else first+(k-first)%period
    def good(k):return representative(k) not in fails
    # Include one extra cycle, since k=1 may lie in the periodic portion.
    reps=range(1,len(states)+1)
    power=all(good(k) for k in range(2,len(states)+2))
    assert (good(2) and good(3))==power
    assert all(not(good(k) and good(m)) or good(k+m) for k in reps for m in reps)
    assert rev or not any(good(k) for k in reps)
    # Properly distinct existential readings. Elementwise choice and triplewise choice.
    elt=all(any(V[a] not in bad for V in states) for a in I)
    triple=all(T[a][u] or any(not T[V[a]][v] for V in states) for a in I for u,v in pairs)
    result=(rev,good(1),good(2),good(3),power,elt,triple)
    if verbose:print(f'{verbose} n={n}, cycle starts at {first}, period {period}, R/1/2/3/all/element/triple={"".join("Y" if x else "N" for x in result)}, failing representatives {fails}')
    return result

def small():
    # All labelled monoids of orders 2 to 5 with fixed distinct zero 0 and unit 1.
    for n in range(2,6):
        T=[[0]*n for _ in range(n)]
        for i in range(n):T[i][1]=T[1][i]=i
        pairs=list(product(range(2,n),repeat=2))
        stats=Counter()
        for values in product(range(n),repeat=len(pairs)):
            for (i,j),v in zip(pairs,values):T[i][j]=v
            # Only triples without 0,1 need an associativity check before classify.
            if all(T[T[x][y]][z]==T[x][T[y][z]] for x in range(2,n) for y in range(2,n) for z in range(2,n)):
                stats[classify(T,1)]+=1
        print(f'n={n}: {n**len(pairs)} operation tables, {sum(stats.values())} associative, {sum(v for k,v in stats.items() if k[4])} power-symmetric')

def negatives():
    # Strictly upper-triangular 3x3 matrices over F2 form a nonunital ring.
    U=[(a<<1)|(b<<2)|(c<<5) for a,b,c in product(range(2),repeat=3)]
    op=lambda x,y:matrixmul(x,y,3)
    assert all(not op(op(x,y),z) for x,y,z in product(U,repeat=3))
    assert op(1<<5,1<<1)==0 and op(1<<1,1<<5)==1<<2
    print('Nonunital control: all length-three products vanish, but E23 E12=0 and E12 E23=E13.')
    # Same fixed triple, wrong quantifier order, unital M5(F2).
    E=lambda i,j:1<<(5*i+j)
    a=sum(E(i,i+1) for i in range(4));b=E(3,4);c=E(4,3)
    V=a; cases=[]
    for k in range(1,6):
        mult=lambda j,l:matrixmul(j,l,5)
        cases.append((mult(mult(V,b),c),mult(mult(V,c),b)))
        V=mult(V,a)
    assert all(x and y for x,y in cases[1:3]) and cases[3]==(0,E(0,4))
    print('Fixed-triple control in M5(F2): (a^kbc,a^kcb) for k=1..5 in row-major bits:',cases)
    # Illegal cancellation of a prefix: in Z/4, 2^2*1*1=0 but 2*1*1!=0.
    assert (2**2)%4==0 and 2%4!=0

if __name__=='__main__':
    if not __debug__:raise SystemExit('Checks require asserts')
    for n in [1,4]:
        assert all(classify([[x*y%n for y in range(n)] for x in range(n)],1%n,'Z/'+str(n)))
    assert not any(classify([[matrixmul(x,y,2) for y in range(16)] for x in range(16)],9,'M2(F2)'))
    assert classify(*quaternion(),'F2[Q8]')==(True,False,True,True,True,True,True)
    assert classify(*boundary(2,{0}),'top 4 monoid')==(True,False,False,True,False,True,True)
    assert classify(*boundary(3,{0,2}),'top 5 monoid')==(True,False,True,False,False,True,True)
    negatives()
    small()
    print('All exact checks passed.')
