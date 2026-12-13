from itertools import combinations
from sys import argv
rooms={x+y*1j for x in (0,2,4) for y in (0,2,4)}
edges={ (a+b)/2 for a,b in combinations(rooms,2) if abs(a-b)==2 }
steps=dict(E=1,W=-1,S=1j,N=-1j)
def trees():
 for e in combinations(edges,8):
  cells=rooms.union(e); seen={0}
  for _ in range(16):seen |= {x+d for x in seen for d in steps.values()} & cells
  if seen==cells:yield cells
mazes=list(trees());assert len(mazes)==192
for word in argv[1:]:
 bad=0
 for m in mazes:
  for x in m:
   for c in word:
    if x+steps[c] in m:x+=steps[c]
   bad+=x!=4+4j
 print(len(word),bad,'failures of 3264',word)
