def restricted_size(n, gates, Z):
    # gates: list of (op, [i, j]); output = last gate. Inputs in Z set to 0. Returns gates left after constant propagation.
    w = []
    for i in range(n): w.append(('c', 0) if Z >> i & 1 else ('x', i))
    nodes = {}
    for op, ins in gates:
        a, b = w[ins[0]], w[ins[1]]
        if op == 'and':
            if ('c', 0) in (a, b): r = ('c', 0)
            elif a == ('c', 1): r = b
            elif b == ('c', 1): r = a
            elif a == b: r = a
            else: r = ('g', op, min(a, b), max(a, b))
        else:
            if ('c', 1) in (a, b): r = ('c', 1)
            elif a == ('c', 0): r = b
            elif b == ('c', 0): r = a
            elif a == b: r = a
            else: r = ('g', op, min(a, b), max(a, b))
        w.append(r)
    seen = set()
    def walk(r):
        if r[0] == 'g' and r not in seen:
            seen.add(r); walk(r[2]); walk(r[3])
    walk(w[-1])
    return len(seen)
