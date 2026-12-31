"""Check the excluded endpoint prime and the translated triangle without the readers."""
from math import prod
import json

def price(axis,i):
    return i+int(i>0) if axis=='T' else axis*i

def six_dim(tilted,p):
    cost=['T' if tilted else 2,1,1,6 if tilted else 3,2,2]
    height=p-1
    L=12
    limit=height*L
    # For each cost, propagate total mass and sum of grades.
    dp={0:(1,0)}
    for c in cost:
        z={}
        for s,(v,mu) in dp.items():
            for i in range(limit+1):
                u=price(c,i)+s
                if u>limit:break
                n,f=z.get(u,(0,0))
                z[u]=(n+v,f+mu+v*i)
        dp=z
    moment=sum(a for _,a in dp.values())
    observed=(6+moment)%p
    if p==7:
        e=[12 if a=='T' else 12//a for a in cost]
        assert prod(e)==124416
        assert (sum(e)*prod(e)-(6-int(tilted)))%7==moment%7==0
        assert observed==6 and observed!=int(tilted)
    else:
        assert observed==int(tilted)
    return dict(block='T' if tilted else 'R',p=p,row=height,moment=moment,eta=int(tilted),decoded=observed,in_domain=(p>7))

def triangle():
    # At q=2, divide (1+2t)(1+2t+4t^2) by (1-t)(1-4t)(1-8t^2).
    coef=[1,4,8,8,0,0]
    for k,m in [(1,1),(1,4),(2,8)]:
        for i in range(k,6):coef[i]+=m*coef[i-k]
    assert coef[5]==5889 and (-2)**2*coef[5]%3==0 and 2**0%3==1
    return dict(height=5,value_at_2=coef[5],lhs_mod3=0,rhs_mod3=1)

if __name__=='__main__':
    print(json.dumps(dict(blocks=[six_dim(t,p) for t in (True,False) for p in (7,11,13)],
        reference_triangle=triangle(),endpoint_failures_expected=2,
        outside_family_failure_expected=1,unexpected_failures=0),indent=2))
