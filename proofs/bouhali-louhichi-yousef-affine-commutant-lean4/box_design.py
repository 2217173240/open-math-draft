"""Calibrate a second, monotonicity-based certificate with small integer boxes."""
from dataclasses import dataclass
S=10**15
@dataclass
class Box:
    l:int
    h:int
    def __add__(self,o):
        return Box(self.l+o.l,self.h+o.h)
    def __sub__(self,o):
        return Box(max(self.l-o.h,0),max(self.h-o.l,0))
    def __mul__(self,o):
        return Box(self.l*o.l//S,self.h*o.h//S+1)
    def __repr__(self):
        return f'[{self.l/S:.9g},{self.h/S:.9g}]'
def rat(n,d):
    return Box(S*n//d,S*n//d+1)
def D(n,x):
    return rat(n,(x+1)*(x+n+1))
def approx(n,x):
    # |R_n - n/3 - n*(3-n)/6*(1-t)| <= 10 (1-t)^2.
    a=rat(n,3*(x+1))
    b=rat(abs(n*(3-n)),6*(x+1)*(x+2))
    q=(a+b if n<3 else a-b)
    e=rat(20,(x+1)*(x+2)*(x+3)).h
    return Box(q.l-e,q.h+e)
def table(N):
    rows={}
    for x in reversed(range(N+3)):
        if x>=N:
            a,b,c=map(lambda n:approx(n,x),(2,4,5))
            j=Box(0,(a*c).h)
        else:
            a,b,c,j=rows[x+3]
            a=a+D(2,x)
            b=b+D(4,x)
            c=c+D(5,x)
            j=j+D(2,x)*c
        rows[x]=(a,b,c,j)
    return rows
def row(v,x):
    k2,k4,k5,j=v[x]
    _,b,c,_=v[x-1]
    A=D(1,x)
    B=D(2,x)
    C=rat(1,x*(x+1))
    U=rat(2,x+1)
    return [A,B,A*k4,A*k5,B*k5,b-k4,U*(b-k4),c-k5,U*(c-k5),C,C*k2,C*j]
def contour(v,x,K):
    r=[Box(0,0)]*12
    for y in range(x,x+3*K,3):
        r=[s+(a-b) for s,a,b in zip(r,row(v,y),row(v,y+1))]
    return [Box(s.l,s.h+a.h) for s,a in zip(r,row(v,x+3*K))]
def stats(K,N):
    v=table(N)
    cs=[contour(v,x,K) for x in (1,2,3)]
    import certificate as cert
    def I(b):
        return cert.I(b.l*(cert.S//S),b.h*(cert.S//S))
    cc=[list(map(I,c)) for c in cs]
    den=cert.det
    a,b,p,d,e,r=(z for c in cc[:2] for z in
        (-2*c[0],-c[5]+c[6]+2*c[2],-c[7]+c[8]+2*c[3]))
    u=den(-2*p,b,-2*r,e)/den(a,b,d,e)
    v4=den(a,-2*p,d,-2*r)/den(a,b,d,e)
    t=cc[0]
    v2=(-t[0]*u+t[2]*v4+2*t[3]-t[7]+t[8]+2*t[4])/(2*t[1])
    X=[I(v[1][0])*t[9]-t[10] for t in cc[1:]]
    Z=[t[11]-I(v[1][3])*t[9] for t in cc[1:]]
    Y=[-t[5]+t[6] for t in cc[1:]]
    fin=v2*den(X[0],Y[0],X[1],Y[1])+den(Z[0],Y[0],Z[1],Y[1])
    print(K,N,den(a,b,d,e),u,v4,v2,fin)
    return cs,v
if __name__=="__main__":
    for K in (40,64,80,96,128,160):
        stats(K,3*K+5)
    cs,v=stats(80,500)
    for c in cs:print(c)
    print(v[1])
