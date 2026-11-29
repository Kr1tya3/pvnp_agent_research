import re,sys
def evalnat(s):
    s=s.strip()
    # convert Nat.lor (Nat.shiftLeft X 64) Y
    s=s.replace('Nat.lor','LOR').replace('Nat.shiftLeft','SHL')
    def LOR(a,b): return a|b
    def SHL(a,b): return a<<b
    # make python-callable: LOR (A) B -> need parse; do recursive descent
    toks=re.findall(r'\(|\)|LOR|SHL|0x[0-9a-f]+|\d+',s)
    pos=[0]
    def atom():
        t=toks[pos[0]]; pos[0]+=1
        if t=='(':
            v=expr(); assert toks[pos[0]]==')'; pos[0]+=1; return v
        if t=='LOR': a=atom(); b=atom(); return a|b
        if t=='SHL': a=atom(); b=atom(); return a<<b
        return int(t,0)
    def expr():
        return atom()
    return atom()
def load(fn):
    txt=open(fn).read()
    d={}
    for m in re.finditer(r'^def (bigNat_\d+) : Nat := (.*)$',txt,re.M):
        d[m.group(1)]=evalnat(m.group(2))
    d['NN']=int(re.search(r'^def NN : Nat := (\d+)',txt,re.M).group(1))
    for nm in ['segsX','segsY']:
        d[nm]=eval(re.search(r'^def %s : List \(ℕ × ℕ\) := (.*)$'%nm,txt,re.M).group(1))
    cm=re.search(r'^def cutMasks : List ℕ := \[(.*)\]$',txt,re.M).group(1)
    # split top-level by '), ('
    parts=[];depth=0;cur=''
    for ch in cm:
        if ch==',' and depth==0: parts.append(cur);cur='';continue
        if ch=='(':depth+=1
        if ch==')':depth-=1
        cur+=ch
    parts.append(cur)
    d['cut']=[evalnat(p) for p in parts]
    rows={}
    for m in re.finditer(r'^def row(\d)g(\d+) : List \(ℕ × ℕ\) := (.*)$',txt,re.M):
        rows.setdefault(int(m.group(1)),[]).extend(eval(m.group(3)))
    d['rows']=rows
    d['txt']=txt
    return d
