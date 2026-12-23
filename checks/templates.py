"""Direct checks for the ordinary and dynamic witnesses."""
from itertools import permutations, product
import csv

def load(filename):
    with open(filename,newline='') as f:
        return [(int(x),int(y),'BGR'.index(c)) for x,y,c in list(csv.reader(f))[1:]]
def check(name,n,arcs,H,dynamic=False):
    assert dynamic or (n<=13 and len(arcs)<=21)
    adj=[{} for _ in range(n)]
    for x,y,c in arcs:
        assert x!=y and x not in adj[y] and (c,c) in H
        s=adj[x].setdefault(y,set())
        assert c not in s
        s.add(c)
        assert len(s)<=1+int(dynamic) and len(adj[x])<=2
    def reach(path,prev):
        r=set()
        for y,C in adj[path[-1]].items():
            if y in path:continue
            if prev and not any((a,b) in H for a in prev for b in C):continue
            r.add(y)
            r.update(reach(path+[y],C))
        return r
    rows=[reach([x],set()) for x in range(n)]
    for k in range(1<<n):
        K={x for x in range(n) if k>>x&1}
        assert any((x in K)==bool(rows[x]&K) for x in range(n)),(name,K)
    print(name,n,'vertices',len(arcs),'arcs',sum(map(len,rows)),'pairs, no kernels')

diag={(i,i) for i in range(3)}
f1=set(product(range(3),repeat=2))-{(0,1)}
check('A',13,load('A.csv'),f1)
check('B',13,load('B.csv'),{(0,0),(1,1),(1,0)},True)
tri=[(i,(i+1)%3,i) for i in range(3)]
check('2',3,tri,diag)
s1=[];s4=[]
for i in range(3):
    j=(i+1)%3
    s1.extend([(i,3+i,0),(3+i,j,1),(3+i,6,2)])
    y,x,w,p=range(4*i,4*i+4)
    s4.extend([(y,x,1),(x,12,0),(x,w,2),(w,p,2),(p,x,2),(w,4*j,0)])
s3=[(0,1,2),(1,2,2),(2,0,2),(0,3,0),(1,4,1),(3,5,1),(4,6,0),(5,1,0),(5,2,0),(6,0,1)]
check('New fork',7,s3,diag|{(2,0),(2,1)})
for i in range(4):
    check('4.'+str(i),13,s4,diag|{(1,2),(2,0)}|{e for j,e in enumerate([(0,2),(2,1)]) if i>>j&1})
for i in range(8):
    check('1.'+str(i),7,s1,diag|{(0,1)}|{e for j,e in enumerate([(1,2),(2,0),(2,1)]) if i>>j&1})
# Exhaust reflexive triples up to relabelling. Compare against block generation.
good=set()
for lab in product(range(2),repeat=3):
    for cut in (True,False):
        good.add(frozenset((i,j) for i,j in product(range(3),repeat=2)
                           if lab[i]==lab[j] or (cut and lab[i]<lab[j])))
assert len(good)==10
cross=sorted(set(product(range(3),repeat=2))-diag)
for m in range(64):
    H=diag|{e for j,e in enumerate(cross) if m>>j&1}
    bad=False
    for b,g,r in permutations(range(3)):
        if (b,g) not in H and (g,b) not in H and (g,r) in H and (r,b) in H:bad=True
        if (b,g) in H and (g,b) not in H and (b,r) not in H:bad=True
        if H==diag or H==diag|{(r,b),(r,g)} or H==set(product(range(3),repeat=2))-{(b,g)}:bad=True
    assert bad==(H not in good)
print('64 reflexive triples, 10 positive tables and 54 covered by the obstructions')
