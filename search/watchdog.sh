#!/bin/bash
# watchdog.sh : every 60 s check the invariants that keep failing, and log ALERT lines (a Monitor wakes Claude on them).
# 1 filler/scanner alive  2 slots full  3 our gap list as fresh as the server's  4 merged statement forms we cannot parse
cd /home/ubuntu/pnp_hard/search; LOG=watchdog.log; R=/home/ubuntu/pnp_hard/pequalnp-proofs
alert(){ k="$1"; shift; now=$(date +%s); last=$(grep "^$k " .wd_last 2>/dev/null | awk '{print $2}'); [ -n "$last" ] && [ $((now-last)) -lt 900 ] && return; grep -v "^$k " .wd_last 2>/dev/null > .wd_tmp; echo "$k $now" >> .wd_tmp; mv .wd_tmp .wd_last; echo "$(date -u +%H:%M) ALERT $k: $*" >> $LOG; }
while true; do
  for s in filler.sh scanner.sh; do ps -eo args | grep -q "^/bin/bash ./$s" || alert dead_$s "$s is not running"; done
  held=$(ps -eo args | grep "^bash /home/ubuntu/pnp_hard/search/beat.sh L-" | awk '{print $NF}' | sort -u | wc -l)
  cap=$(ls -t $R/.pnp/*.json 2>/dev/null | head -1 | xargs -I{} python3 -c "import json,re;n=json.load(open('{}')).get('capacity_note') or '';m=re.search(r'of (\d+) steps',n);print(m.group(1) if m else 0)")
  echo "$(date -u +%H:%M:%S) held=$held cap=$cap" > wd_status.txt
  nf=$(cat .nofree 2>/dev/null || echo 0)
  rd=$(find $R/.pnp -name '*.json' -mmin -10 2>/dev/null | head -1)   # a draw in the last 10 min = churn, not a stall
  if [ -n "$cap" ] && [ "$cap" -gt 0 ] && [ "$held" -lt $((cap - 2)) ] && [ $(( $(date +%s) - nf )) -gt 300 ] && [ -z "$rd" ]; then
    c=$(grep -c "under" .wd_under 2>/dev/null); echo under >> .wd_under; [ "$(wc -l < .wd_under)" -ge 15 ] && alert slots "holding $held of $cap for 15+ min"
  else rm -f .wd_under; fi
  ours=$(python3 -c "import json;print(json.load(open('prep/gaps_scan.json'))['updated_at'])" 2>/dev/null)
  srv=$(curl -s -m 20 -r 0-200 https://data.pequalnp.com/data/desk/gaps.json | grep -o '"updated_at": *"[^"]*"' | head -1 | sed 's/.*"\(20[^"]*\)"/\1/')
  [ -n "$srv" ] && [ -n "$ours" ] && [ "$srv" != "$ours" ] && { a=$(( $(date -d "$srv" +%s) - $(date -d "$ours" +%s) )); [ $a -gt 120 ] && alert stale "our gap list $ours, server $srv"; }
  # every 10 min: forms of statements merged in the last 30 min that the auto-prover cannot parse
  if [ $(( $(date +%s) / 60 % 10 )) -eq 0 ]; then
    git -C $R fetch -q upstream main 2>/dev/null
    python3 -I - <<'PY' >> $LOG
import subprocess, re, sys, time
sys.path.insert(0, '/home/ubuntu/pnp_hard/search/find'); from parse_rep import parse, parse_neg, parse_notq
R = '/home/ubuntu/pnp_hard/pequalnp-proofs'
out = subprocess.run(['git', '-C', R, 'log', 'upstream/main', '--since=30 minutes ago', '--name-only', '--format='], capture_output=True, text=True).stdout.split()
files = [f for f in set(out) if re.match(r'lean/PEqualNP/Outside/L_meta_\d+\.lean$', f)]
# missed: merged by someone else although the desk dealt it to us (and we released it)
import os
drawn = set(re.findall(r'DRAWN (L-[a-z]+-\d+)', open('/home/ubuntu/pnp_hard/search/filler.log').read()))
seenf = '/home/ubuntu/pnp_hard/search/.missed_seen'
seen = set(open(seenf).read().split()) if os.path.exists(seenf) else set()
for f in set(out):
    m = re.match(r'lean/PEqualNP/Outside/(L)_([a-z]+)_(\d+)\.lean$', f)
    if not m: continue
    sid = f'L-{m.group(2)}-{m.group(3)}'
    if sid in drawn and sid not in seen:
        auth = subprocess.run(['git', '-C', R, 'log', 'upstream/main', '-1', '--format=%an', '--', f], capture_output=True, text=True).stdout.strip()
        if auth != 'Kr1tya3':
            print(time.strftime('%H:%M', time.gmtime()), 'ALERT missed:', sid, 'was dealt to us, now merged by', auth)
        seen.add(sid)
open(seenf, 'w').write(' '.join(sorted(seen)))
shapes = {}
for f in files:
    src = subprocess.run(['git', '-C', R, 'show', 'upstream/main:' + f], capture_output=True, text=True).stdout
    m = re.search(r'^theorem PEqualNP\.Outside\.L_meta_\d+ : (.*?) :=', src, re.S | re.M)
    if not m: continue
    st = ' '.join(m.group(1).split())
    while st.startswith('(') and st.endswith(')'): st = st[1:-1].strip()
    if parse(st) or parse_neg(st) or parse_notq(st): continue
    if st.startswith('∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit'): continue   # Table 2 rows: held for the table2 generator (dealt to us since 28 Nov)
    if ('(p q r : Fin (6+D.size))' in st and 'ReadsBack 6 D' in st) or ('(p q r : Fin (7+D.size))' in st and 'ReadsBack 7 D' in st): continue   # ordered outputs (4 or 5 inputs): ord3
    if not (st.startswith('∃') or 'HasCircuitSize' in st[:60] or 'RepSizeAtMost' in st[:70]): continue
    key = re.sub(r'\d+', 'N', st)[:90]
    shapes.setdefault(key, []).append(f.split('_')[-1][:-5])
for k, v in sorted(shapes.items(), key=lambda kv: -len(kv[1]))[:5]:
    if len(v) >= 3: print(time.strftime('%H:%M', time.gmtime()), 'ALERT unhandled_family:', len(v), 'merged in 30 min, e.g. L-meta-' + v[0], '::', k)
PY
  fi
  sleep 60
done
