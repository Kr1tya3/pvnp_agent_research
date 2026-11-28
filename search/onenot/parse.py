import re,sys
def evalnat(s):
    toks=re.findall(r'Nat\.lor|Nat\.shiftLeft|0x[0-9a-f]+|\d+|\(|\)',s)
    pos=0
    def p():
        nonlocal pos
        t=toks[pos]; pos+=1
        if t=='(':
            v=p(); assert toks[pos]==')'; pos+=1; return v
        if t=='Nat.lor': a=p(); b=p(); return a|b
        if t=='Nat.shiftLeft': a=p(); b=p(); return a<<b
        return int(t,0)
    return p()
def bignats(fn):
    d={}
    for line in open(fn):
        m=re.match(r'def (bigNat_\d+|\w+) : (?:Nat|ℕ) := (Nat\.lor.*|0x[0-9a-f]+)$',line.strip())
        if m: d[m.group(1)]=evalnat(m.group(2))
    return d
