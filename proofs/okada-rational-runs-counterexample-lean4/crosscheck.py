"""Pure Python replay of the two counts, determinants and shipped numeric data."""
from pathlib import Path
import json,re
from counts import checks,by_dde,word,leads,sfrac
from independent import moments,triangular
def run():
    checks()
    W=word(3,3,2)
    a=by_dde(W,3,40)
    assert a==json.loads(Path('moments40.json').read_text())
    d=leads(a,0);e=leads(a,1)
    assert len(d)==21 and min(d)>0
    assert len(e)==18 and min(e[:-1])>0 and e[-1]<0
    assert len(str(-e[-1]))==508
    print('Unshifted orders 1..20 positive. Shifted orders 1..16 positive, 17 negative.')
    c=moments(34)
    assert c==a[:34]
    sf=sfrac(c)
    assert len(sf)==34 and min(sf[:-1])>0 and sf[-1]<0
    print('S-fraction coefficients 1..32 positive, 33 negative.')
    L,t=triangular(c)
    cert=json.loads(Path('cert.json').read_text())
    assert t==e[-1]==int(Path('signs40.log').read_text().splitlines()[-1])
    assert cert==dict(moments=c,L=[row[:i+1] for i,row in enumerate(L)],det=t)
    lean=Path('Solution_Full.lean').read_text()
    for k,s in [('wants',cert['moments']),('rows',cert['L'])]:
        r=re.search('def '+k+r' : [^\n]+ := (\[.*?\n\])',lean,re.S)
        assert r and json.loads(r[1])==s
    tex=Path('paper/okada.tex').read_text()
    code,digits=re.findall(r'\\begin\{verbatim\}\n(.*?)\n\\end\{verbatim\}',tex,re.S)
    assert code==Path('paper/check.py').read_text().rstrip()
    assert int(digits.replace('\n',''))==-t
    assert Path('verification/paper-counts.log').read_text().strip()==str(c[:7])+' '+str(t)
    print('Exact counts, integer certificate, Lean inputs, paper listing and decimal digits agree.')
if __name__=='__main__':run()
