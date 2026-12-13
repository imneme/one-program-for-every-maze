from verify import *
w=open('witness78').read().strip()
def trace(word):
 p=list(map(set,mazes));sizes=[]
 for c in word:
  d=steps[c];p=[{x+d if x+d in m else x for x in a} for a,m in zip(p,mazes)]
  sizes.append(sum(map(len,p)))
 return sizes,sum(a!={4+4j} for a in p)
s,b=trace(w);print('all merged at',s.index(192)+1,'bad',b);print('deletion failures',min(trace(w[:i]+w[i+1:])[1] for i in range(len(w))))
