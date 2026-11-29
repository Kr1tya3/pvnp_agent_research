import itertools,subprocess,sys
def sub(T,S,Sp):
    M=[[T>>(5*x+y)&1 for y in range(5)] for x in range(5)]
    rows=[S[min(i,len(S)-1)] for i in range(5)]; cols=[Sp[min(j,len(Sp)-1)] for j in range(5)]
    return sum(M[rows[i]][cols[j]]<<(5*i+j) for i in range(5) for j in range(5))
T=int(sys.argv[1]); k=int(sys.argv[2])
best=[]
for a in (3,4,5):
  for b in (3,4,5):
    if a+b>9: continue
    for S in itertools.combinations(range(5),a):
      for Sp in itertools.combinations(range(5),b):
        o=subprocess.run(['./srch',str(sub(T,S,Sp)),str(k)],capture_output=True,text=True).stdout
        if 'NONE' in o: print(a,b,S,Sp); best.append((a,b))
