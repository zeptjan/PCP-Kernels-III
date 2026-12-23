from itertools import product
# x=0,y=1,z=2, b1=3,b2=4,c1=5,c2=6.
edges=[(0,1,'R'),(1,2,'R'),(2,0,'R'),(0,3,'B'),(1,4,'G'),
       (3,5,'G'),(4,6,'B'),(5,1,'B'),(5,2,'B'),(6,0,'G')]
V=range(7)
assert all(sum(u==x for u,v,c in edges)<=2 for x in V)
assert len({frozenset([u,v]) for u,v,c in edges})==len(edges)
def test(E):
 def reach(x,seen,last):
    row=set()
    for u,v,c in E:
       if x==u and v not in seen and (last=='R' or c==last):
          row.add(v); row.update(reach(v,seen|{v},c))
    return row
 rows=[reach(i,{i},'R') for i in V]
 ks=[]
 for d in product([0,1],repeat=7):
    K={i for i in V if d[i]}
    if all((i in K) != bool(rows[i]&K) for i in V): ks.append(K)
 return rows,ks
rows,ks=test(edges)
print(rows,ks)
assert not ks
bad=[m for m in range(1024) if not test([e for i,e in enumerate(edges) if m>>i&1])[1]]
print('kernel-free arc masks',bad)
assert bad==[1023]
