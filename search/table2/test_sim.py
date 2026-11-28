import sys, re, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/table2')
import sim
src = open(sys.argv[1]).read(); n = int(sys.argv[2])
rows = re.search(r'def rows : List W :=\s*\[(.*?)\]\n', src, re.S).group(1)
vs = []
for m in re.finditer(r'\((0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64 \+\+ (0x[0-9a-f]+)#64', rows):
    a = [int(x, 16) for x in m.groups()]; vs.append((a[0] << 192) | (a[1] << 128) | (a[2] << 64) | a[3])
t = time.time(); L = sim.level0(n, vs); print('level0', len(L))
k = n
while k > 0 and len(L) < 200000:
    tot = sum(sim.tree(k, c) for c in L)
    print('k', k, 'states', len(L), 'tree', tot, 'any', any(sim.opt(k, c) for c in L), f'{time.time()-t:.1f}s', flush=True)
    L = sim.level(L); k -= 1
