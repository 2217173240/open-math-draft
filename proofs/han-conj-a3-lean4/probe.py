"""Exploratory parity split, exact row scaling and modular elimination."""


def moments(p, N):
    assert p[0] == 1
    a = [1]
    for i in range(1, N):
        a.append(sum(p[j] * a[(i-j)//2] for j in range(i%2, min(len(p),i+1),2)))
    return a

def block(a, n, shift=0, h=2):
    def ent(i,j):
        s=i+j+shift
        return (a[s] if i<h and j<h else
                (a[s]-a[s-h])//(1 if i<h else 2) if i<h or j<h else
                (a[s]-2*a[s-h]+a[s-2*h])//2)
    return [[ent(i,j) for j in range(n)] for i in range(n)]

def valuation(a):
    return ((a&-a).bit_length()-1 if a else 1000)
def detmod(M, mod=16, vals=False):
    M = [[x%mod for x in row] for row in M]
    n=len(M)
    det=1
    v=[]
    for i in range(n):
        z,k,j=min((valuation(M[k][j]),k,j) for k in range(i,n) for j in range(i,n))
        v.append(z)
        if z>=mod.bit_length():
            det=0
            v.extend([1000]*(n-i-1))
            break
        M[i],M[k]=M[k],M[i]
        if i!=k: det=-det
        if i!=j:
            for row in M:
                row[i],row[j]=row[j],row[i]
            det=-det
        det=(det*M[i][i])%mod
        inv=pow(M[i][i]>>z,-1,mod)
        for row in M[i+1:]:
            c = ((row[i]>>z)*inv)%mod
            if c:
                row[i:]=[(x-c*y)%mod for x,y in zip(row[i:],M[i][i:])]
    return ([x for x in v if x] if vals else det%mod)

if __name__=='__main__':
    g=moments([1,8,2,0,-1],600)
    b=g[::2]
    f=moments([1,2,-1],300)
    r=moments([1,-2,-1],300)
    d=[(b[i+4]-2*b[i+2]+b[i])//2 for i in range(len(b)-4)]
    for row in [b,f,r,d,d[::2],d[1::2]]:
        print(' '.join(str(x%8) for x in row[:60]))
        print(''.join(str(x%2) for x in row[:120]))
    for m in range(2,33):
        print(m,*(str(detmod(block(a,m,s),256,True)).ljust(9) for a,s in [(b,0),(b,1),(f,1),(r,1)]),detmod(block(g,2*m,0,4),256,True))
