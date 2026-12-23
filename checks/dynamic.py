"""Independent checks. Python 3.10+. Run from the folder containing candidate.csv."""
import csv
from itertools import product
from pathlib import Path

def check(n, arcs, rule, name, save=False):
    outgoing=[{} for _ in range(n)]
    for x,y,a in arcs:
        assert x!=y and a not in outgoing[x].get(y,set())
        outgoing[x].setdefault(y,set()).add(a)
    if save:
        with open(name+'.csv','w',newline='') as fp:
            w=csv.writer(fp)
            w.writerow(['source','target','colour'])
            w.writerows(arcs)
    reach=[0]*n
    paths=set()
    def visit(path,last_set):
        for y,s in outgoing[path[-1]].items():
            if y in path: continue
            if last_set and not any((a,b) in rule for a in last_set for b in s):
                continue
            reach[path[0]] |= 1<<y
            paths.add(path+(y,))
            # Pass the entire bundle on to the next turn.
            visit(path+(y,),s)
    for x in range(n): visit((x,),None)
    independent=absorbent=0
    kernels=[]
    for k in range(1<<n):
        i=all(not (k & (1<<x)) or not (k & reach[x]) for x in range(n))
        a=all((k & (1<<x)) or (k & reach[x]) for x in range(n))
        independent+=i
        absorbent+=a
        if i and a: kernels.append(k)
    print(name,'vertices',n,'arcs',len(arcs),'paths',len(paths),
          'pairs',sum(r.bit_count() for r in reach),'subsets',1<<n,
          'independent',independent,'absorbent',absorbent,'kernels',kernels)
    assert not kernels
    return paths

with Path('candidate.csv').open() as fp:
    base=[(int(r['source']),int(r['target']),r['colour']) for r in csv.DictReader(fp)]
def expand(edges):
    return [(x,y,a) for x,y,c in edges for a in ('BG' if c=='R' else c)]
h3=set(product('BG',repeat=2))-{('B','G')}
h1={('B','B'),('G','G')}
f1=set(product('BGR',repeat=2))-{('B','G')}
assert len(base)==21 and len(expand(base))==24
p=check(13,base,f1,'F1')
d=check(13,expand(base),h3,'H3',True)
assert p==d and len(p)==84
print('All positive-length path vertex sequences match.')
# Trimmed ten-vertex variant of the 2024 Figure 5 expansion.
# Indices 3i,3i+1,3i+2 represent y_i,x_i,w_i. Vertex 9 is the sink.
edges=[]
for j in (0,3,6):
    edges.extend([(j,j+1,'G'),(j+1,9,'B'),(j+1,j+2,'R'),
                  (j+2,j+1,'R'),(j+2,(j+3)%9,'B')])
check(10,expand(edges),h1,'H1',True)
check(3,[(0,1,'B'),(1,2,'B'),(2,0,'B')],set(),'MissingLoop')
