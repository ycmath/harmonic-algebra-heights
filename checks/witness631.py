"""Read the 631-dimensional witness directly from its 49-row signed plan.

Compute the normalized height numerators by residue boxes. Use exact
binomial coefficients for the moment, and forward polynomial division
for the remote scalar. Neither computation uses a predicted recurrence
period, a predicted leading ratio, or the amount encoded by the signs.
Checks the whole infinite g array via the cost-preserving cut formula.
"""
from pathlib import Path
from math import prod,comb
from functools import lru_cache
from collections import Counter
from hashlib import sha256
import json
import re
D=Path(__file__).resolve().parents[1]
src=D/'lean' if (D/'lean').is_dir() else D/'proof'/'lean'
f=D/'manuscript'/'plan12.tex'
sha=sha256(f.read_bytes()).hexdigest()
def printed_table():
    # The printed table goes down each column before moving to the next.
    cols=[[]for _ in range(4)]
    for text in f.read_text().splitlines():
        if '&' not in text or not text.startswith('$') or text.startswith('$c$'):continue
        slots=text.rstrip('\\').split('&')
        assert len(slots)==8
        for j in range(4):
            spec,mult=[s.strip().strip('$') for s in slots[2*j:2*j+2]]
            if not spec:
                assert not mult
                continue
            rec={r:[] for r in 'aqpw'}
            for i,v in enumerate(spec.split(r'\,')):
                a,b,w=re.fullmatch(r'(\d)(?:_\{(\d+)\}\^\{(\d+)\})?',v).groups()
                rec['a'].append(int(a))
                rec['q'].append(int(b or '1'))
                for t in (w or ''):
                    rec['p'].append(i)
                    rec['w'].append(int(t))
            rec.update(k=len(rec["a"]),l=len(rec["w"]))
            cols[j].append((rec,int(mult)))
    return sum(cols,[])
def proof_table():
    tables={}
    for case in sorted(src.glob('YnCase*.lean')):
        for i,desc,sign in re.findall(r'def b(\d\d) : Data where\s+(.*?)\s+total :=.*?def rec\1 : Record :=\s+⟨b\1,(-?\d+),',case.read_text(),flags=re.S):
            q={}
            for k,w in re.findall(r'([klaqpw]) := !?(\[[^\]]*\]|\d+)',desc):
                q[k]=json.loads(w)
            assert i not in tables
            tables[i]=(q,int(sign))
    order=re.findall(r'rec(\d\d)',(src/'YnSchedule.lean').read_text().split('def schedule')[1].split('def plan')[0])
    assert set(order)==set(tables) and len(set(order))==len(order)==49
    return [tables[i] for i in order]
terms=printed_table()
assert len(terms)==49 and proof_table()==terms, "printed plan and Lean parameters differ"
L=12

def axes(row,tilted):
    assert len(row['a'])==len(row['q'])==row['k'] and len(row['w'])==len(row['p'])==row['l']
    assert all(0<=p<row['k'] for p in row['p']) and sum(row['a'])==L-8
    z=[(1,1,0),(1,1,0),(6 if tilted else 3,1,0)]
    for i,(a,b) in enumerate(zip(row['a'],row['q'])):
        ws=[w for w,p in zip(row['w'],row['p']) if p==i]
        assert (b==1 if not ws else b>=2)
        z.append((a,b,sum(ws)))
        z.extend((w,1,0) for w in ws)
    for a,b,w in z:
        assert a>0 and not L%a and 0<=w<=a and 1<=b<=a*b-w and L%(a*b-w)==0
    return tuple(z)
def belongs_formally(row):
    z=axes(row,True)[3:]
    vals=[1,6,*[a for a,b,w in z],*[a*b-w for a,b,w in z]]
    return all(a%b==0 or b%a==0 for a in vals for b in vals)
def cost(axis,t):
    a,b,w=axis
    return a*t-w*(t//b)
def period(axis):
    a,b,w=axis
    return b*(L//(a*b-w))
@lru_cache(None)
def box(az,tilt):
    """Bivariate encoded N. The tilted axis is split at exponent 0."""
    V=Counter({(0,0):1})
    for ax in az:
        nxt=Counter()
        for (s,j),v in V.items():
            for u in range(period(ax)):
                nxt[s+cost(ax,u),j+u]+=v
        V=nxt
    N=Counter()
    for (s,j),v in V.items():
        if tilt:
            h=(s+L-1)//L
            N[h,j]+=v
            N[h+1,j+L]-=v
            for i in range(1,L+1): N[(s+i+1+L-1)//L,j+i]+=v
        else:
            for i in range(L//2): N[(s+2*i+L-1)//L,j+i]+=v
    e=[L if tilt else L//2]+[period(t) for t in az]
    d=len(e)
    assert all(0<=h<=d or not v for (h,j),v in N.items())
    def push(fun):
        out=[0]*(d+1)
        for (h,j),v in N.items():
            if v: out[h]+=v*fun(j)
        return out
    W=push(lambda j:1)
    assert sum(W)==prod(e)
    return W,push(lambda j:j),push(lambda j:pow(2,j,243)),e

@lru_cache(None)
def profile(az,T):
    M=17
    DP=Counter({(0,0,1):1})
    for ax in az:
        nxt=Counter()
        for i in range(M+1):
            c=cost(ax,i)
            assert c>=i
            if c>M:continue
            shifts=[cost(ax,j) for j in range(i+1)
                    if cost(ax,j)+cost(ax,i-j)==c and cost(ax,j)<=12]
            for (w,g,m),v in DP.items():
                if w+c>M:continue
                u=0
                for t in shifts:u|=m<<t
                nxt[w+c,g+i,u&8191]+=v
        DP=nxt
    first=[0]*13
    tail=[0]*18
    for (s,j,m),v in DP.items():
        if T and not m&4096: tail[s-j]+=v
        if s>12:continue
        for i in range(13):
            if s+(i+int(i>0) if T else 2*i)<=12:
                first[i+j]+=v
    return first,tail
def mul(a,b):
    if len(a)<len(b): a,b=b,a
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(b):
        if v:
            for j,u in enumerate(a):
                c[i+j]+=u*v
    return c
def poly_at(n,v,d):
    return sum(c*comb(n-i+d,d) for i,c in enumerate(v) if i<=n)
def fast_mod_h(n,v,e,m):
    """Independent even/odd coefficient extraction mod m."""
    P=[z%m for z in v]
    Q=[1]
    for i in [0]+e: Q=[x%m for x in mul(Q,[1,-pow(2,i,m)])]
    while n:
        V=[x if i%2==0 else -x for i,x in enumerate(Q)]
        P=[z%m for z in mul(P,V)[n%2::2]]
        qq=mul(Q,V)
        assert all(not x for x in qq[1::2])
        Q=[z%m for z in qq[::2]]
        n//=2
    assert Q[0]==1
    return P[0]

def run(left):
    V=[1]; H=[1]; der=[0]; E=[]; atoms=0
    G1=[0]*13;Gtail=[0]*18
    for row,m in terms:
        T=(m>0)==left
        az=axes(row,T)
        b,bd,g,e=box(az,T)
        assert b==box(axes(row,not T),not T)[0]
        g1,tail=profile(az,T)
        for _ in range(abs(m)):
            der=[x+y for x,y in zip(mul(der,b),mul(H,bd))]
            H=mul(H,b)
            V=[x%243 for x in mul(V,g)]
            E+=e
            G1=[x+y for x,y in zip(G1,g1)]
            Gtail=[x+y for x,y in zip(Gtail,tail)]
            atoms+=1
    G1[0]-=atoms-1
    d=len(E)
    assert atoms==79 and d==631
    n=118097; p=641
    # Direct step-by-step convolution with the d+1 geometric factors.
    u=V+[0]*(n+1-len(V))
    for i in [0]+E:
        const=pow(2,i,243)
        for j in range(1,n+1):u[j]=(u[j]+const*u[j-1])%243
    remote=fast_mod_h(n,V,E,243)
    assert remote==u[n]
    assert sum(c*pow(2,j,243) for j,c in enumerate(G1))%243==u[1]
    exactM=poly_at(p-1,der,d)+sum(E)*poly_at(p-2,H,d+1)
    return dict(d=d,t=atoms,hstar=H,g1=G1,g_high_reverse_defects=Gtail,
        moment_exact=exactM,moment_mod641=exactM%641,scalar_mod243=u[-1],
        moment_decode=(d-exactM)%p,scalar_decode=next(a for a in range(127)
            if pow(2,a,243)==pow(-2,d,243)*u[-1]%243))

if __name__=="__main__":
    S=[run(i) for i in (True,False)]
    for k in ('d','t','hstar','g1','g_high_reverse_defects'):
        assert S[0][k]==S[1][k]
    invalid_chains=[i+1 for i,(x,m) in enumerate(terms) if not belongs_formally(x)]
    leaders=[]
    for side in S:
        vals=[side[k] for k in ('moment_mod641','scalar_mod243','moment_decode','scalar_decode')]
        leaders.append(vals)
    assert leaders==[[591,73,40,40],[592,158,39,39]]
    for k in ('g1','g_high_reverse_defects'):
        numbers=','.join(str(i)for i in S[0][k])
        body=re.sub(r'\s|\\\\\[-?\d+pt\]|&','',(D/'manuscript'/'example.tex').read_text())
        assert numbers in body, (k,numbers)
    assert sum(m for x,m in terms if m>0)==40 and sum(-m for x,m in terms if m<0)==39
    print(json.dumps(dict(input_sha256=sha,terms=len(terms),lean_plan_matches=True,
        chain_violations_by_row_one_based=invalid_chains,blocks_per_side=79,
        dimension=631,common_hstar=True,common_all_generators=True,
        first_generator_row=S[0]['g1'],higher_reverse_defects=S[0]['g_high_reverse_defects'],
        readouts_M640_scalar118097_and_two_decodes=leaders,failures=0),indent=2))
