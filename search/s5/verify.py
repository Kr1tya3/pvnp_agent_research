import sys
def cyl(t,s):
    if t=='R': return sum(1<<(5*x+y) for x in range(5) if s>>x&1 for y in range(5))
    return sum(1<<(5*x+y) for y in range(5) if s>>y&1 for x in range(5))
def run(lines):
    V={};G=[]
    for l in lines:
        p=l.split()
        if p[0]=='V': V[int(p[1])]=cyl(p[2],int(p[3]))
        if p[0]=='G': G.append((int(p[1]),int(p[2]),int(p[3])))
    vals=[]
    for op,a,b in G:
        x=vals[a] if a>=0 else V[-1-a]; y=vals[b] if b>=0 else V[-1-b]
        vals.append(x&y if op else x|y)
    return vals
if __name__=='__main__':
    T=int(sys.argv[1]); v=run(open(sys.argv[2]).read().splitlines()); print(v[-1]==T, v[-1], T)
