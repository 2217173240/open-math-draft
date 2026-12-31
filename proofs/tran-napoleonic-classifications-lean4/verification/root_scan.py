"""A bounded search for two distinct admissible values of u for fixed c,t."""
from fractions import Fraction as F
from math import isqrt

def search():
    for c in sorted({F(i,j) for j in range(2,16) for i in range(1,j)}):
        for s in sorted({F(i,j) for j in range(1,22) for i in range(1,36)}):
            # s=t^2. The quadratic variable is v=u/t.
            if c*s >= 1-c:break
            R=4*c**3
            den=c*c*s+(1-c)**2
            L=R*(c*c*s-(1-c)**2)/den
            N=R*2*c*(1-c)/den
            a=2*c*c*s
            b=s*(2*L-N*(1-s))
            d=2*c*c*(3+2*s)-2-L*(1-s)-2*s*N
            if d<=0:continue
            discr=b*b-4*a*d
            if discr<=0:continue
            w=F(isqrt(discr.numerator),isqrt(discr.denominator))
            if w*w!=discr:continue
            cases=[]
            for v in [(-b+w)/(2*a),(-b-w)/(2*a)]:
                if v<=0 or v==1 or (1+s*v*v)*c*c>=1:continue
                g=1-s*(1+2*v)
                h=2+v-s*v
                j=L*h-N*g
                if not j:continue
                p=2*c*c*(1+s)-1
                r=2*c*c*(1+s*v*v)-1
                assert 1+2*p*p*r-2*p*p-r*r==j*j*s
                rho=(c*c*(1+2*p+r)+L*(1-2*c+c*s*(1+2*v))-c*N*s*(2+v)+c*(R-L)*s+(1-c)*N*s*v)/(4*c*c*(1-c)**2)
                if F(-1,2)<rho<1:cases.append((v,p,r,1 if j>0 else -1,rho))
            if len(cases)==2:yield c,s,cases
if __name__=='__main__':
    rows=list(search())
    print('pair count',len(rows))
    for c,s,cases in rows[:10]:print('c, t^2',c,s,'cases',*[tuple(map(str,row)) for row in cases])
