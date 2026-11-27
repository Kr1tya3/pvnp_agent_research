import sys, os
sys.path.insert(0, '/home/ubuntu/pnp_hard/search')
exec(open('/home/ubuntu/pnp_hard/search/check_small.py').read().split("E = lambda")[0])
E = lambda s: [(int(e[0]),int(e[1])) for e in s.split(',')]
run('C6+OR02', 6, E('01,12,23,34,45,50'), [5,6,7], extra=('OR',0,2))
run('C6+AND02', 6, E('01,12,23,34,45,50'), [5,6,7], extra=('AND',0,2))
run('C7', 7, E('01,12,23,34,45,56,60'), [8,9,10])
