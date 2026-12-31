"""Lifted pairings. D is N_1 and L is the first shift of the functional L in the paper."""

from probe import moments

def times(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def add(a,b):
    c=[0]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]^=x%2
    for i,x in enumerate(b): c[i]^=x%2
    return c

g=moments([1,8,2,0,-1],12000)
b=g[::2]
D=[(b[i+2]-2*b[i+1]+b[i])//2 for i in range(len(b)-2)]
L=[D[i]-D[i-1] for i in range(1,len(D))]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def poly(p):return '+'.join('y^'+str(i) for i,c in enumerate(p) if c)
def gen():
    a=[]
    p=[1]
    q=[]
    for i in range(1000):
        if i%3!=2:q=add(q,p)
        if i%3==0:r=q
        if i%3==1:yield r,q
        a,p=p,add(a,times([1,1],p))

if __name__=='__main__':
    for j,(r,q) in enumerate(gen()):
        if j>25:break
        s=times(q,q)
        print(j, 'D(r²),D(q²),D(Yq²),D(q),q(1), L(q²), L(Yq²)',
              dot(D,times(r,r))%4,dot(D,s)%4,dot(D[1:],s)%4,dot(D,q)%2,sum(q)%2,dot(L,s)%4,dot(L[1:],s)%4,poly(q) if j<6 else '')
    print('D', ''.join(str(x%4) for x in D[:90]))
    print('L', ''.join(str(x%4) for x in L[:90]))
    print('D_even', ''.join(str(x%2) for x in D[:180:2]))
    print('D_odd', ''.join(str(x%2) for x in D[1:180:2]))
