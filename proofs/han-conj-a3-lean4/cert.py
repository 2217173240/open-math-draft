"""Binary orbit of two congruences. B_i = M_(i+1) and D_i = N_(i+1) in the paper."""

# States represent (D or B, power of Y) added linearly mod 4 on Z^{2n}.
def T(s,e):
    a={}
    def ad(d,i,x): a[d,i]=(a.get((d,i),0)+x)%4
    for (d,k),c in s.items():
        for l,x in ([(0,c)] if e==0 else [(4,c),(5,2*c),(6,c)]):
            i,r=divmod(k+l,2)
            if d=='B':
                if r:ad('B',i,2*x)
                else: ad('B',i,x);ad('B',i-1,-x)
            else:
                if r:ad('B',i,2*x)
                else:ad('D',i-1,x);ad('B',i,-x);ad('B',i-1,-x)
    return {k:x for k,x in sorted(a.items()) if x}
def orbit(seeds):
    q=seeds[:]
    i=0
    while i<len(q):
        s=q[i]
        for e in [0,1]:
            u=T(s,e)
            if u not in q:q.append(u)
        i+=1
    return q
if __name__=='__main__':
    q=orbit([{('D',2):1},{('D',3):1}])
    print(len(q))
    for i,s in enumerate(q[:100]):print(i,q.index(T(s,0)),q.index(T(s,1)),s)
