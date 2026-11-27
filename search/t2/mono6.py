import sys
sys.argv = ['x', sys.argv[1]]
exec(open('/home/ubuntu/pnp_hard/search/t2/t2.py').read().split('for s in range(1, 12):')[0])
for s in range(5, 8):
    C = search(s, False)
    if C: print('MONO_MIN', s, C); break
else: print('MONO_MIN >7')
