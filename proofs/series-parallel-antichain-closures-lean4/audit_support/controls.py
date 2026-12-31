"""Source Figures 5-7 and ambiguity tests independent of the solver's samples."""
from orders import *
def stats(P):
    n=len(P);V=set(range(n));le=lambda i,j:i==j or bool(P[j]>>i&1)
    records=[]
    for bits in range(1<<n):
        C=set(members(bits))
        X={i for i in V if any(le(i,j) for j in C)}
        Y={j for j in V if any(le(i,j) for i in C)}
        if X&Y!=C:continue
        s={i for i in C if not any(le(j,i) for j in C-{i})}
        t={i for i in C if not any(le(i,j) for j in C-{i})}
        assert X=={i for i in V if any(le(i,j) for j in t)}
        assert Y=={j for j in V if any(le(i,j) for i in s)}
        records.append((len(s),len(t),len(X),len(Y),len(C),bits))
    return records
def histograms(P):
    recs=stats(P)
    def project(f):
        return Counter(v for s,t,d,u,z,b in recs for v in [f(s,t,d,u,z)] if v!=None)
    out={"pf":project(lambda s,t,x,y,z:(x,y) if z==1 else None),
        "interval":project(lambda s,t,x,y,z:(x,y,z) if s==t==1 else None),
        "ideals":project(lambda s,t,x,y,z:x if x==z else None),
        "c96":project(lambda s,t,x,y,z:(x,y,z)),
        "c100":project(lambda s,t,x,y,z:(s,t,z)),
        "c101":project(lambda s,t,x,y,z:(x,t) if x==z else None),
        "c101*":project(lambda s,t,x,y,z:(y,s) if y==z else None),
        "He":project(lambda s,t,x,y,z:(t,x,y)),
        "TT":project(lambda s,t,x,y,z:(t,x,y,z)),
        "c102":project(lambda s,t,x,y,z:(x,y) if z==s else None),
        "c102*":project(lambda s,t,x,y,z:(x,y) if z==t else None)}
    assert out["c102"]==out["c102*"]==direct(P)
    return out
if __name__=="__main__":
    # Hasse diagrams transcribed manually as strict transitive predecessor masks.
    figures=[
        (5,"pf",(0,1,1,1,0,16,48),(0,1,1,0,8,8,24)),
        (6,"interval",(0,1,1,1,1,0,32,32,96,160),(0,1,1,1,5,0,32,32,32,160)),
        (7,"ideals",(0,0,2,2,14),(0,1,3,0,8))]
    for num,label,P,Q in figures:
        assert generated(P) and generated(Q) and canon(P)!=canon(Q)
        a,b=histograms(P),histograms(Q)
        assert a[label]==b[label] and a["c102"]!=b["c102"]
        for x in [P,Q]:
            A=histograms(x);B=histograms(transpose(x))
            assert A["c101"]==B["c101*"] and swap(A["c102"])==B["c102"]
            for key,perm in [("c96",(1,0,2)),("c100",(1,0,2)),("interval",(1,0,2))]:
                assert {tuple(p[i] for i in perm):v for p,v in A[key].items()}==B[key]
        E=diff(a["c102"],b["c102"])
        p=min(E)
        print("Figure",num,"orders",P,Q,"agree on",[k for k in a if a[k]==b[k]],"F differs at",p,a["c102"][p],b["c102"][p])
    witness={}
    orders=[()]
    for n in range(1,8):
        orders=all_orders(orders)
        for P in orders:
            if not avoids_N(P):continue
            bins=defaultdict(dict)
            for s,t,x,y,z,bits in stats(P):
                for name,index,value in [("c96",(x,y,z),s==z),("He",(t,x,y),s==z),("c100",(s,t,z),(x,y) if s==z else None),
                    ("c101",(x,z),y if z==s else None),("c102",(x,y),z if z==s else None)]:
                    if value==None:continue
                    bucket=bins[name,index];bucket[value]=bits
                    if len(bucket)>1 and name not in witness:witness[name]=(P,index,dict(bucket))
            if len(witness)==5:break
        if len(witness)==5:break
    for k,v in sorted(witness.items()):print("term ambiguity",k,v)
    assert len(witness)==5
    print("PASS")
