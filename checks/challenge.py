"""Cross-check global dynamic paths directly against independent local formulas.
Usage: python challenge.py PATH_TO_DATA. Requires assertions.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import csv, random, sys
assert __debug__ and sys.version_info >= (3,10)
root=Path(sys.argv[1])
def load(f):
    with (root/f).open() as file:
        return [(int(x),int(y),c) for x,y,c in list(csv.reader(file))[1:]]
def host(ms,E):
    edges=[]
    z=4*len(ms)
    for i,m in enumerate(ms):
        a,b,c,d=range(4*i,4*i+4)
        options=[(a,b,'B'),(b,c,'B'),(b,c,'G'),(b,z,'G'),(c,a,'B'),(c,d,'G'),(d,b,'G')]
        edges.extend(e for j,e in enumerate(options) if m>>j&1)
    return edges+[(4*i+3,4*j+2,'B') for i,j in E]
def reach(n,arcs,H):
    adj=[defaultdict(set) for _ in range(n)]
    for x,y,c in arcs:
        assert x!=y and c not in adj[x][y]
        adj[x][y].add(c)
    # Positive-length paths. Extension only uses compatibility at this turn.
    rows=[0]*n
    for i in range(n):
        stack=[(i,1<<i,None)]
        while stack:
            x,seen,prior=stack.pop()
            for y,s in adj[x].items():
                if not (seen>>y&1) and (prior is None or any((a,b) in H for a in prior for b in s)):
                    rows[i]|=1<<y
                    stack.append((y,seen|(1<<y),s))
    return rows
def kernel_list(rows):
    # Direct equations. Propagate forced zeroes and ones, then branch.
    n=len(rows); allv=(1<<n)-1
    def solve(K,unknown):
        while True:
            before=unknown
            for i,row in enumerate(rows):
                b=1<<i
                if row&K:
                    if b&K:return
                    unknown &= ~b
                elif not row&unknown:
                    if b&unknown:
                        K|=b; unknown^=b
                    elif not b&K:return
            if before==unknown:break
        if not unknown:
            assert all(bool(K>>i&1)!=bool(K&r) for i,r in enumerate(rows))
            yield K
        else:
            b=unknown&-unknown
            yield from solve(K,unknown^b)
            yield from solve(K|b,unknown^b)
    return set(solve(0,allv))
def local(m,q):
    A,B,G,Z,C,D,E=[(m>>i)&1 for i in range(7)]
    for k in range(16):
        a,b,c,d=[(k>>i)&1 for i in range(4)]
        hits=(A and (b or B and (c or G and D and (d or q))),
              Z or (B or G) and (c or C and a or G and D and (d or q)),
              C and (a or A and b) or D and (d or q or E and (b or Z)),
              q or E and (b or Z or (B or G) and (c or C and a)))
        if all(x!=y for x,y in zip((a,b,c,d),hits)):
            yield k, c or C and (a or A and b)
T={(m,q):list(local(m,q)) for m in range(128) for q in (0,1)}
types=defaultdict(list)
for m in range(128):
    types[tuple(tuple(sorted({t for _,t in T[m,q]})) for q in (0,1))].append(m)
for sig,ms in types.items():print('Response',sig,'masks',len(ms),ms)
assert sorted(map(len,types.values()))==[1,7,28,92]
print('One-row deletions (bit,mask,local selections and outputs for q=0 and q=1)')
for j in range(7):
    m=127^(1<<j)
    print(j,m,T[m,0],T[m,1])
def predicted(ms,E):
    n=len(ms)
    for t in product((0,1),repeat=n):
        lists=[]
        for i,m in enumerate(ms):
            q=any(t[y] for x,y in E if i==x)
            lists.append([k for k,b in T[m,q] if b==t[i]])
        for ks in product(*lists):
            yield (1<<(4*n))+sum(k<<(4*i) for i,k in enumerate(ks))
H3={('B','B'),('G','G'),('G','B')}
def challenge(ms,E):
    rows=reach(4*len(ms)+1,host(ms,E),H3)
    actual=kernel_list(rows)
    expect=list(predicted(ms,E))
    assert actual==set(expect) and len(actual)==len(expect),(ms,E,actual,expect)
    return len(actual)
tri=[(0,1),(1,2),(2,0)]
B=load('B.csv')
A=load('A.csv')
assert Counter(B)==Counter(host([127]*3,tri))
assert len(A)==21 and len(B)==24
F=set(product('BGR',repeat=2))-{('B','G')}
assert reach(13,B,H3)==reach(13,A,F)
for f,n,H in [('A.csv',13,F),('B.csv',13,H3),('H1.csv',10,H3-{('G','B')})]:
    rows=reach(n,load(f),H)
    I=U=K=0
    for m in range(1<<n):
        ind=all(not m&r for i,r in enumerate(rows) if m>>i&1)
        absb=all(m&r for i,r in enumerate(rows) if not (m>>i&1))
        I+=ind;U+=absb;K+=ind and absb
    print(f,'pairs, I, A, K',sum(r.bit_count() for r in rows),I,U,K)
    assert not K
for e in [[],[(0,1)],[(1,0)],[(0,1),(1,0)]]:
    hist=Counter(challenge(ms,e) for ms in product(range(128),repeat=2))
    print('All two-block masks',e,'kernel multiplicity',dict(sorted(hist.items())))
    assert not hist[0]
rng=random.Random(20261223)
cases=Counter()
for _ in range(3500):
    n=rng.randrange(3,7)
    E=[(i,j) for i in range(n) for j in range(n) if i!=j and rng.randrange(2)]
    ms=[rng.choice([127,127,127,98,123,125,rng.randrange(128)]) for _ in range(n)]
    cases[n,challenge(ms,E)>0]+=1
print('Random exact kernel family comparisons by (order, existence)',dict(sorted(cases.items())))
for m in [98,0,127,111,8,112]:
    print('Triangle plus exit 0->3, mask at 3',m,'kernels',challenge([127]*3+[m],tri+[(0,3)]))
for n in [3,4,5,7,9]:
    E=[(i,(i+1)%n) for i in range(n)]
    assert challenge([127]*n,E)==(0 if n%2 else 2)
    lost=challenge([119]*n,E)
    a,b=2,1
    for _ in range(n):a,b=b,b+3*a
    assert lost==a
    singles=[challenge([127^(1<<j)]+[127]*(n-1),E) for j in range(7)]
    singles.append(challenge([127]*n,E[1:]))
    assert singles==[1,1,1,1 if n%2 else 4,1,2,1,1]
    print('cycle',n,'sink isolated',lost,'single deletions',singles)
def verify_bound(name,n,arcs,H):
    assert all((y,x) not in {(i,j) for i,j,_ in arcs} for x,y,_ in arcs)
    out=max(len({y for x,y,_ in arcs if x==i}) for i in range(n))
    rows=reach(n,arcs,H)
    assert not kernel_list(rows)
    print(name,'order',n,'arcs',len(arcs),'max out-neighbours',out,'pairs',sum(r.bit_count() for r in rows))
fork=[];gap=[]
for i,j in tri:
    x,y,z=range(3*i,3*i+3)
    fork.extend([(x,y,'R'),(y,z,'R'),(z,x,'R'),(x,3*j+1,'B'),(x,3*j+2,'B'),(y,3*j,'G')])
    a,b,c,d=range(4*i,4*i+4)
    gap.extend([(a,b,'G'),(b,12,'B'),(b,c,'B'),(b,c,'G'),(c,d,'B'),(d,b,'B'),(c,4*j,'B')])
verify_bound('fork',9,fork,{('R','R'),('B','B'),('G','G'),('R','B'),('R','G')})
verify_bound('dynamic symmetric gap',13,gap,H3-{('G','B')})
print('PASS')
