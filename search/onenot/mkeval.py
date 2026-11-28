# Build a computable evaluation file from the template's definitions.
import re,sys
KEEP=('def ','noncomputable def ','structure ','abbrev ','noncomputable section','section','end','variable','namespace','open ','import','inductive ')
def blocks(lines):
    cur=None
    for ln in lines:
        if ln and not ln[0].isspace():
            if cur: yield cur
            cur=[ln]
        else:
            if cur is not None: cur.append(ln)
    if cur: yield cur
def fixrec(s):
    # replace R.rec (motive := fun _ => T) with  myR (β := T)
    out=[];i=0
    pat=re.compile(r'(Bool|List|Nat|X)\.rec \(motive := fun _ => ')
    while True:
        m=pat.search(s,i)
        if not m: out.append(s[i:]); break
        out.append(s[i:m.start()])
        j=m.end(); depth=1
        while depth:
            c=s[j]
            if c=='(': depth+=1
            elif c==')': depth-=1
            j+=1
        T=s[m.end():j-1]
        out.append('ev%s (β := %s)'%(m.group(1),T))
        i=j
    return ''.join(out)
def build(template_lines, upto_marker='section circuit'):
    res=[]
    for b in blocks(template_lines):
        h=b[0]
        if h.startswith(upto_marker): break
        if h.startswith('set_option') or h.startswith('lemma') or h.startswith('theorem') or h.startswith('include') or h.startswith('omit'):
            continue
        if h.startswith('variable') and 'hn' in h: continue
        if h.startswith(KEEP) or h.startswith('end'):
            res.append(fixrec(''.join(b)))
    return res
HDR='''universe u
@[macro_inline] def evBool {β : Sort u} (f t : β) (c : Bool) : β := match c with | false => f | true => t
def evList {α : Type} {β : Sort u} (n : β) (c : α → List α → β → β) : List α → β
  | [] => n
  | a :: l => c a l (evList n c l)
def evNat {β : Sort u} (z : β) (s : Nat → β → β) : Nat → β
  | 0 => z
  | n + 1 => s n (evNat z s n)
'''
if __name__=='__main__':
    src=open(sys.argv[1]).read().split('\n')
    lines=[l+'\n' for l in src]
    bl=build(lines)
    out=[]
    for b in bl:
        if b.startswith('import'): out.append(b); continue
    body=[b for b in bl if not b.startswith('import')]
    # X.rec needs X defined; define evX after structure X
    txt=''.join(body)
    txt=txt.replace('structure Cm where','def evX {β : Sort u} (h : W → Nat → Nat → Nat → β) (x : X) : β := h x.w x.s x.q x.u\nstructure Cm where',1)
    txt=txt.replace('noncomputable section core','section core').replace('noncomputable def','def').replace('\nnoncomputable section\n','\nsection\n')
    txt=re.sub(r'def st \(n : Nat\) \(f : Nat → Bool\) : Bool := .*\n','def st (n : Nat) (f : Nat → Bool) : Bool := f n\n',txt)
    txt=re.sub(r'def pos \(t : Nat\) : Bool := .*\n','def pos (t : Nat) : Bool := !(Nat.beq t 0)\n',txt)
    txt=re.sub(r'def prd \(t : Nat\) \(h : Nat → Bool\) : Bool := .*\n','def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | s + 1 => h s\n',txt)
    ns=re.search(r'namespace (\S+)',txt).group(1)
    txt=txt.replace('namespace '+ns, 'namespace '+ns+'\nnoncomputable section\n'+HDR,1)
    open(sys.argv[2],'w').write(''.join(out)+txt+'\nend\n'+(sys.argv[3] if len(sys.argv)>3 else ''))
