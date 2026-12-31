#!/usr/bin/env python3
"""A small second reader of the AFTD certificate data embedded in Solution_Full.lean.
Checks integer cyclic spacings and exact rational bounds independently of Lean's bit tests.
"""
import re
from fractions import Fraction as F
from pathlib import Path
if not __debug__:
    raise RuntimeError("Checks require assertions")
s = Path(__file__).with_name("Solution_Full.lean").read_text()
rows = []
for periods, gap, masks in re.findall(r"Book.row ⟨\[([\d,]+)\],(\d+),\[([0-9a-fA-Fx,]+)\]⟩",s):
    a = list(map(int,periods.split(',')))
    length = int(gap)
    mask = [int(x,0) for x in masks.split(',')]
    assert len(a)==len(mask) and length>0
    merged = 0
    for p,b in zip(a,mask):
        merged |= b
        uses = [i for i in range(length) if b>>i & 1]
        if uses:
            assert min(v-u for u,v in zip(uses,uses[1:]+[uses[0]+length])) >= p
    assert merged==(1<<length)-1
    rows.append(a)
assert len(rows)==910
print("Verified 910 cyclic calendars, including the boundary gap.")
C=F(30221,24480)
def weight(d):
    return F(1,d if d<=9 else d-1)
total=[0,0,0]
print("arity  small leaves  calendar leaves  splits")
for n in range(1,18):
    raw=re.search(rf"^def t{n} : Cert := (.*)$",s,flags=re.M).group(1)
    tokens=iter(re.findall(r'Cert\.\w+|\d+',raw))
    seen=[0,0,0]
    def check(lo,hi):
        tag=next(tokens)
        if tag=='Cert.small':
            assert sum(map(weight,lo))+F(1,max(9,max(lo)-1))<C
            seen[0]+=1
        elif tag=='Cert.word':
            a=rows[int(next(tokens))]
            assert len(a)<=n and all(x<=y for x,y in zip(hi,a))
            seen[1]+=1
        else:
            assert tag=='Cert.cut'
            i,k=int(next(tokens)),int(next(tokens))
            assert 0<=i<n
            seen[2]+=1
            check(lo,[min(x,k) if j<=i else x for j,x in enumerate(hi)])
            check([max(x,k+1) if j>=i else x for j,x in enumerate(lo)],hi)
    check([3]*n,[18]*n)
    assert next(tokens,None) is None and sum(seen[:2])==seen[2]+1
    total=[x+y for x,y in zip(total,seen)]
    print(f"{n:4}   {seen[0]:9}   {seen[1]:12}  {seen[2]:8}")
print("Total",*total)
