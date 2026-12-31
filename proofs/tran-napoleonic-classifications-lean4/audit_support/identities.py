"""Independent symbolic cross-checks supplementary to geometry.py. No numerical comparisons."""
from sympy import symbols, cancel, factor, Rational as Q, sqrt, expand, discriminant, Matrix, diff
c,x,y,z,t,u,v,e,d,L,M,b,n,r,p,q=symbols('c x y z t u v e d L M b n r p q')
K=4*c**2*(1-c)**2; R=4*c**3; W=(1+x*x)*(1+y*y)
G=1-x*y-y*z-z*x;H=x+y+z-x*y*z
A=1+p+q+r; Delta=1+2*p*q*r-p*p-q*q-r*r
side=lambda f:2*c*c*(1+f*f)-1
mapping={p:side(x),q:side(y),r:side(z)}
Quad=lambda a:a*a*(x*x+y*y+z*z)+2*a**3*(1-G)-(1-a)**2*(1+2*a)
def check(label,a,b=0):
    assert cancel(a-b)==0,(label,factor(a-b))
    print('OK',label)
check('Gram determinant',Matrix([[1,r,q],[r,1,p],[q,p,1]]).det(),Delta)
check('Gram completion',A*A+Delta,2*(1+p)*(1+q)*(1+r))
check('phase radius',(A*A+Delta).subs(mapping),R**2*(G*G+H*H))
check('central product reduction',(L*G+M*H)*(1-x*y)+(L*H-M*G)*(x+y),W*(L+M*z))
for s in [-1,1]:
    check('quadric identity '+str(s),A.subs(mapping)-s*R*G,2*Quad(s*c))
    check('symmetric output determinant '+str(s),Delta.subs({p:v,q:v,r:v}),(1-v)**2*(1+2*v))
    # Independent failures of a signless reconstruction, with strict bounds on all sides.
    a=Q(1,5) if s==1 else Q(2,3)
    h=5+sqrt(11) if s==1 else (15+sqrt(385))/16
    w=2*sqrt(h)/(h-1)
    coords={c:a,x:sqrt(h),y:sqrt(h),z:w}
    T2=(1-a*a)/(a*a)
    assert s*(T2-h)>0 and s*(T2-w*w)>0
    check('unsigned quadric strict-domain '+str(s),Quad(s*c).subs(coords))
    check('H zero '+str(s),H.subs(coords))
    check('impossible positive determinant '+str(s),Delta.subs(mapping).subs(coords))
# Evaluation from scalar products of actual unit vectors as in the paper.
check('chord determinant',(1-p)*(1+p-2*((1+p-2*c)/(2*(1-c)))**2)*2*(1-c)**2,(1-p)**2*(1+p-2*c*c))
check('hyperbolic unit',2*c*c*x*x+(1-side(x))*c*c,(1-c*c)*(1+side(x)))
check('hyperbolic supplementary exclusion',c*c*x*x-(1-c*c)*side(x),(2*c*c-1)*(c*c*x*x-(1-c*c)))
B0=c*c*(L*G+M*H)+L*(1-2*c+c*(1-G))-c*M*(x+y+z)
P=B0+c*(R-L)*x*y+(1-c)*M*z
wx=c*(1+x*x)-1;wy=c*(1+y*y)-1
check('chord raw to P',wx*wy*(L*G+M*H)-(L*H-M*G)*(wx*y+wy*x)+x*y*(4*c**4*W-L*G-M*H),W*P)
check('cyclic gap',P-P.xreplace({x:y,y:z,z:x}),(x-z)*(c*y*(R-L)-(1-c)*M))
check('principal output',(1-c)*P.subs({L:R,M:0}),K*c*(1-c+c*(1-G)))
iso={x:t,y:t,z:u}; a=c*t;b=1-c
D=a*a+b*b; l=R*(a*a-b*b)/D;m=2*R*a*b/D
check('circle factor',b*b*(L*L+(a*(R-L)/b)**2-R*R),(R-L)*(D*(R-L)-2*R*b*b))
check('other intersection',l*l+m*m,R*R)
check('other intersection line',a*(R-l),b*m)
check('exceptional size',P.subs(iso).subs({L:l,M:m}),K*(1+side(t)-2*c)/(2*(1-c)))
eq=(A.subs(mapping)-l*G-m*H).subs(iso)
check('exceptional leading coefficient',diff(eq,u,2)/2,2*c*c)
check('exceptional discriminant',discriminant(eq,u),16*c*c*(1-c)*(c*c*(1+t*t)-1)**2*(side(t)-(3*c-2))/D**2)
for height,ratios in [(Q(3,20),(Q(5,6),Q(8,3))),(Q(1,8),(Q(2),Q(2)))]:
    num={c:Q(2,3),t:sqrt(height)}
    check('both roots '+str(height),eq.subs(num),Q(8,9)*(u-sqrt(height)*ratios[0])*(u-sqrt(height)*ratios[1]))
    for ratio in ratios:
        vals={**num,u:sqrt(height)*ratio}
        signed=(l*H-m*G).subs(iso).subs(vals)
        assert signed<0
        print('ratio',ratio,'signed determinant',factor(signed))
check('hyper family completion',Quad(-c).subs(iso),c*c*((u-2*c*t)**2-2*(2*c-1)*(1+c)*(t*t-(1+c)/(2*c*c))))
check('hyper derivative',diff(Quad(-c).subs(iso),u),2*c*c*(u-2*c*t))
check('spherical diagonal factor',-(1-side(t))*(c*(1+t*t)-1)-R*t*(3*t-t**3),-2*(1+c-c*t*t)*(3*c*c*t*t-(1-c)**2))
check('diagonal side relation',side(t).subs(t*t,(1-c)**2/(3*c*c)),(8*c*c-4*c-1)/3)
check('diagonal sign',3-(1-c)**2/(3*c*c),(4*c-1)*(2*c+1)/(3*c*c))
check('diagonal Gram exception',1+2*(8*c*c-4*c-1)/3,(4*c-1)**2/3)
print('PASS')
