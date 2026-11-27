# 7-cycle shards: gate GI = OR(x0, wire WI); no other gate reads wire 0; a later AND reads wire 7+GI; wire WI true at some x with x0=x1=x6=0
import os as _o; GI = int(_o.environ.get('GI', 4)); WI = int(_o.environ.get('WI', 9))
cl.append([op(GI, 'or')]); cl.append([sel(GI, 0, 0)]); cl.append([sel(GI, 1, WI)])
for g in range(s):
    if g == GI: continue
    cl.append([-sel(g, 0, 0)])
    cl.append([-sel(g, 1, 0), op(g, 'not')])   # a binary gate may not read wire 0 (a NOT's dummy second selector is wire 0)
zs = []
for k in range(GI + 1, s):
    z = pool.id(('readk', k)); zs.append(z)
    ida = op(k, 'id') if 'id' in ops else None
    cl.append([-z, op(k, 'and')] + ([ida] if ida else []))   # Lean AND with two inputs, or AND [a] (id)
    cl.append([-z, sel(k, 0, 7 + GI), sel(k, 1, 7 + GI)])
    if ida: cl.append([-z, -ida, sel(k, 0, 7 + GI)])
cl.append(zs)
cl.append([val(WI, r) for r, t in rows if not (r & 1) and not (r >> 1 & 1) and not (r >> 6 & 1)])
