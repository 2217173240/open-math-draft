"""Exploratory m=3 coefficient tests. Run with Python and mpmath.
Here x is the input degree plus one. H(n,x)=sum D(n,x+3k)."""
import mpmath as mp

mp.mp.dps = 35
m = 3
def H(n,x):
    return (mp.digamma(mp.mpf(x+1)/m)-mp.digamma(mp.mpf(x+n+1)/m))/m

def D(n,x):
    return mp.mpf(-n)/((x+1)*(x+n+1))

def residue(f,x):
    return mp.nsum(lambda k:f(x+m*k), [0,mp.inf])

def delta(f,x):
    return residue(lambda y:f(y)-f(y+1),x)

def trace(f,x):
    def comm(y):
        return (y-1)/(y+1)*f(y-1)-y/(y+2)*f(y)
    return delta(comm,x)

def one(x):
    return mp.mpf(1)

def h4(x):
    return H(4,x)

def h5(x):
    return H(5,x)

def negone(f,x):
    return mp.fsum((residue(lambda y:D(2,y)*f(y),x),
                    -residue(lambda y:D(2,y)*f(y),1)))

def check():
    print("For s=1 and s=2 the x=m-q boundary tests on polynomial perturbations")
    print("are triangular on b_j, j>=2 (b_j=conjugate Taylor coefficient).")
    for s in (1,2):
        for j in range(2,8):
            q=m+s-j
            x=max(1,m-q)
            coeff=mp.mpf(x-j)/(x+1)
            assert coeff < 0
            print(f"s={s}, q={q}, x={x}, coefficient of b_{j} is {float(coeff):.6g}")
    print("For s=-1 the q=0 test uses b1*C1 and b2*C2.")
    B=mp.matrix([[ (j+1)*(H(j,x+1)-H(j,x)-
                         (mp.mpf(1)/((x+1)*(x+2)) if x<j else 0))
                   for j in (1,2)] for x in (1,2)])
    print("q=0 determinant",mp.det(B))
    print("q=1 slopes for C1, b1*C2",H(1,2)-H(1,1),2*(H(2,2)-H(2,1)))
    A=mp.matrix([[delta(lambda y:D(-1,y)*(H(2,y)-H(2,1)),x),
                      4*(H(2,x)-H(2,x+1))+
                      (mp.mpf(4)/((x+1)*(x+2)) if x<3 else 0)]
                     for x in (2,3)])
    print("s=-1, q=-1, columns b0^2*C2 and b3*C2",A,mp.det(A))
    print("For b1 nonzero and s=1,2 the q=0 equations are")
    T=mp.matrix([[trace(f,x) for f in (one,h4,h5)] for x in (1,2)])
    print(T)
    print("s=1 determinant",mp.det(T[:,:2]))
    u,v=mp.lu_solve(T[:,:2],-2*T[:,2])
    print("s=2 requires C1/(b1*C5), b0*C4/(b1*C5)",u,v)
    a=delta(lambda y:D(1,y)*(u+v*h4(y)+2*h5(y))+
            (y-1)/(y+1)*h5(y-1)-(y+1)/(y+3)*h5(y),1)
    c=-a/(2*(H(2,1)-H(2,2)))
    print("C2/(b0*C5) from q=1",c)
    # A fixed cutoff here is exploratory. Accelerate H and tails by the recurrence.
    L=1000
    vals={i:H(5,i) for i in range(3*L+6,3*L+9)}
    tails={i:residue(lambda y:D(2,y)*(c+h5(y)),i)
           for i in range(3*L+6,3*L+9)}
    for i in range(3*L+5,0,-1):
        vals[i]=vals[i+3]+D(5,i)
        tails[i]=tails[i+3]+D(2,i)*(c+vals[i])
    def first(y):
        return D(-1,y)*(tails[y]-tails[1])
    def second(y):
        return (y-1)/(y+1)*(h4(y-1)-h4(y))
    E=mp.matrix([[mp.fsum(first(x+3*k)-first(x+1+3*k) for k in range(L)),
                  delta(second,x)] for x in (2,3)])
    print("s=2 q=-1, columns b0^3*C5 and 2*b1^2*C4",E,mp.det(E))

if __name__=="__main__":
    check()
