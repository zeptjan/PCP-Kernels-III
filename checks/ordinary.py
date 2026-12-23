"""Finite stress tests for the ordinary H-path audit, with no external packages."""
import csv
from itertools import combinations, permutations, product
from pathlib import Path
assert __debug__, "Run with Python assertions enabled."
V=range(3)
arcs=list(permutations(V,2))
loops={(i,i) for i in V}
# Figure 4 scanned in row order. 0 = left, 1 = top, 2 = right.
figure=[
 ('K3','01 10 02 20 12 21'), ('two-to-one','01 21'),('3K1',''),('F4','10 12 21 02'),
 ('K2+K1','01 10'), ('arrow+K1','01'),('F1','01 10 12 21 02'),('C3','10 02 21'),
 ('K1-to-K2','01 12 02 21'), ('T3','01 02 12'), ('F2','01 10 12'),('symmetric-P3','01 10 12 21'),
 ('K2-to-K1','10 01 12 02'), ('one-to-two','10 12'), ('F3','01 12 21'),('directed-P3','01 12')]
good={'K3','K2+K1','K1-to-K2','K2-to-K1'}
def rel(s): return loops|{tuple(map(int,t)) for t in s.split()}
def trans(h):
    return all((u,w) in h for u,v in h for x,w in h if v==x)
def orbit(h):
    return {frozenset((p[i],p[j]) for i,j in h) for p in permutations(V)}
def simulate(n,E,h):
    assert len({(a,b) for a,b,c in E})==len(E)
    assert all(0<=a<n and 0<=b<n and a!=b and c in V for a,b,c in E)
    adj=[[] for _ in range(n)]
    for a,b,c in E: adj[a].append((b,c))
    reach=[0]*n
    for i in range(n):
        todo=[(i,None,1<<i)]
        while todo:
            x,c,m=todo.pop()
            for y,d in adj[x]:
                if not (m>>y&1) and (c is None or (c,d) in h):
                    reach[i]|=1<<y
                    todo.append((y,d,m|(1<<y)))
    cnt=0
    for m in range(1<<n):
        if all(bool(m>>i&1)!=bool(m&reach[i]) for i in range(n)): cnt+=1
    return cnt,sum(x.bit_count() for x in reach)
with open('candidate.csv') as f:
    original=[(int(e['source']),int(e['target']),'BGR'.index(e['colour'])) for e in csv.DictReader(f)]
def witness(h):
    if not trans(h):
        a,b,c=next((i,j,k) for i,j,k in permutations(V) if (i,j) in h and (j,k) in h and (i,k) not in h)
        if (c,a) in h:
            return 'return',13,[(x,y,(a,c,b)[colour]) for x,y,colour in original]
        E=[]
        for i in (0,3,6):
            E.extend([(i,i+1,a),(i+1,9,c),(i+1,i+2,b),(i+2,i+1,b),(i+2,(i+3)%9,c)])
        return 'no return',10,E
    if h==loops: return 'antichain',3,[(i,(i+1)%3,i) for i in V]
    for a,b,c in permutations(V):
        if (a,b) in h and (b,a) not in h and (a,c) not in h:
            E=[]
            for i in (0,2,4): E.extend([(i,i+1,a),(i+1,(i+2)%6,b),(i+1,6,c)])
            return 'subdivision',7,E
    a,b,c=next((x,y,z) for x,y,z in permutations(V) if h==loops|{(x,y),(x,z)})
    return 'six-cycle',6,[(i,(i+1)%6,(b,c)[i%2]) for i in range(6)]+[(i,(i+3)%6,a) for i in range(6)]
def check_figure():
    catalog={}
    with open('figure4.tsv','w') as out, open('witnesses.csv','w',newline='') as edgefile:
        w=csv.writer(edgefile)
        w.writerow(['pattern','source','target','colour'])
        print('Figure 4','nonloop turns','orbit size','transitive','proof','vertices','arcs','reachable pairs','kernels',sep='\t',file=out)
        for name,s in figure:
            h=rel(s)
            group=orbit(h)
            assert set(group).isdisjoint(catalog)
            catalog.update({k:name for k in group})
            row=[name,s,len(group),trans(h)]
            if name in good:
                row+=['positive proof','-','-','-','-']
            else:
                for k in group:
                    case,n,e=witness(k)
                    count,pairs=simulate(n,e,k)
                    assert count==0
                case,n,e=witness(h)
                count,pairs=simulate(n,e,h)
                row+=[case,n,len(e),pairs,count]
                for arc in e: w.writerow([name,*arc])
            print(*row,sep='\t',file=out)
    assert len(catalog)==64 and sum(n in good for n in catalog.values())==10
    assert simulate(3,[(0,1,0),(1,2,0),(2,0,0)],set())==(0,3)
    assert simulate(3,[(0,1,0),(1,2,0),(2,0,0)],{(0,1),(1,0)})==(0,3)
    print('Figure 4: all 16 types, 64 labelled relations, all 54 negative labelled cases checked.')
    print('Missing-loop tests: passed.')
    return catalog
def structural(catalog):
    # Compare the induced triple test against directly generated block patterns.
    bad=set()
    for h,name in catalog.items():
        if name not in good:bad.add(sum(1<<k for k,p in enumerate(arcs) if p in h))
    for n in range(6):
        X=range(n)
        idx={p:i for i,p in enumerate(permutations(X,2))}
        accepted={(1<<len(idx))-1}
        for bits in product((0,1),repeat=n):
            for order in [False,True]:
                accepted.add(sum(1<<k for (i,j),k in idx.items() if bits[i]==bits[j] or (order and bits[i]<bits[j])))
        triples=[[idx[t[i],t[j]] for i,j in arcs] for t in combinations(X,3)]
        valid=set()
        for m in range(1<<len(idx)):
            for a,b,c,d,e,f in triples:
                code=((m>>a&1)|((m>>b&1)<<1)|((m>>c&1)<<2)|((m>>d&1)<<3)|((m>>e&1)<<4)|((m>>f&1)<<5))
                if code in bad: break
            else: valid.add(m)
        assert valid==accepted
        print(f'{n} colours: {len(valid)} accepted of {1<<len(idx)} reflexive patterns. Block and induced-triple tests agree.')
def comp(P,Q,X):
    return {(x,y) for x in X for y in X if any((x,z) in P and (z,y) in Q for z in X)}
def kernel(K,R,X):
    return all((x,y) not in R for x,y in permutations(K,2)) and all(any((x,y) in R for y in K) for x in X)
def union_kernel(P,Q,X):
    S=set()
    R=P|Q
    for _ in range(len(X)+1):
        assert all((x,y) not in R for x,y in permutations(S,2))
        U={x for x in X if all((x,y) not in R for y in S)}
        assert all((x,y) not in P for x in S for y in U)
        if not U:return S
        t=next(t for t in sorted(U) if all((t,y) not in P or (y,t) in P for y in U))
        S={s for s in S if (s,t) not in Q}|{t}
    raise AssertionError()
def composition_kernel(P,Q,X):
    if not X: return set()
    b=next(b for b in sorted(X) if all((y,b) not in Q or (b,y) in Q for y in X))
    B={x for x in X if (x,b) in Q}
    U={x for x in X if any((x,y) in P for y in B)}
    S=composition_kernel(P,Q,X-U)
    R=comp(P,Q,X)
    for x in sorted(B):
        if all((x,y) not in R for y in S): return S|{x}
    return S
def positive():
    for n in range(5):
        X=set(range(n))
        L={(x,x) for x in X}
        A=list(permutations(X,2))
        pre=[]
        for t in range(1<<len(A)):
            h=L|{e for k,e in enumerate(A) if (t>>k)&1}
            if trans(h):pre.append(h)
        for P,Q in product(pre,repeat=2):
            assert kernel(union_kernel(P,Q,X),P|Q,X)
            assert kernel(composition_kernel(P,Q,X),comp(P,Q,X),X)
        print(f'Order {n}: {len(pre)**2} ordered preorder pairs passed both positive algorithms.')
if __name__=='__main__':
    structural(check_figure())
    positive()
