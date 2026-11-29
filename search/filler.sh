#!/bin/bash
# Keep the desk slots full: every 5 minutes, if fewer than CAP live beat loops run, draw a step.
CAP=${CAP:-1}; i=0
cd /home/ubuntu/pnp_hard/pequalnp-proofs
while true; do
  n=$(pgrep -f '^bash /home/ubuntu/pnp_hard/search/beat.sh L-' | wc -l)
  if [ "$n" -lt "$CAP" ]; then
    i=$((i+1)); if [ $((i % 2)) -eq 0 ]; then QS=("--level solid --kind prove" "" "--level solid"); else QS=("" "--level solid --kind prove" "--level solid"); fi   # no --level warmup: warmup negations are never proved by anyone (0 of 256)
    for q in "${QS[@]}"; do
      out=$(flock /home/ubuntu/pnp_hard/search/find/submit.lock tools/pnp.sh next --another $q 2>&1)   # never draw (writes a skeleton) while a pipeline is submitting
      id=$(echo "$out" | grep -oE '^(STEP|UNIT) +L-[a-z]+-[0-9]+' | awk '{print $2}')
      echo "$out" | grep -qiE "(no step|no unit) is free" && date +%s > /home/ubuntu/pnp_hard/search/.nofree
      if [ -n "$id" ] && ps -eo args | grep -q "^bash /home/ubuntu/pnp_hard/search/beat.sh $id\$"; then
        echo "$(date -u +%H:%M) ALREADY HELD $id (desk handed it again)" >> /home/ubuntu/pnp_hard/search/filler.log; continue
      fi
      if [ -n "$id" ]; then
        nohup /home/ubuntu/pnp_hard/search/beat.sh $id >/dev/null 2>&1 &
        title=$(echo "$out" | grep -E '^(STEP|UNIT)' | cut -c1-220)
        rep=""; wasseen=""; grep -qw "$id" /home/ubuntu/pnp_hard/search/seen.txt && { rep=" REPEAT"; wasseen=1; }
        echo "$(date -u +%H:%M) DRAWN $id [$q]$rep :: $title" >> /home/ubuntu/pnp_hard/search/filler.log
        grep -qw "$id" /home/ubuntu/pnp_hard/search/seen.txt || echo " $id" >> /home/ubuntu/pnp_hard/search/seen.txt
        # flags: reductions open on this lease, and our capacity (wake Claude when either changes for the better)
        python3 -I - "$id" <<'PY' >> /home/ubuntu/pnp_hard/search/filler.log
import json, re, sys, os
i = sys.argv[1]; d = json.load(open(f'/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/{i}.json'))
t = d.get('lease', {}).get('terms', {}); g = d['gap']; note = d.get('capacity_note') or ''
m = re.search(r'of (\d+) steps', note); cap = int(m.group(1)) if m else 0
f = '/home/ubuntu/pnp_hard/search/capacity.txt'
last = int(open(f).read().strip() or 0) if os.path.exists(f) else 3
if cap > last: print(f'CAPACITY UP {last} -> {cap} ({note})')
if cap > last: open(f, 'w').write(str(cap))
if t.get('reductions_open'): print(f'REDOPEN {i} depth={g.get("depth")} level={t.get("level")} binder={g["statement"].strip().startswith("∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit)")}')
PY
        rep=$(python3 /home/ubuntu/pnp_hard/search/find/parse_rep.py "$(python3 -c "import json;print(json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/$id.json'))['gap']['statement'])")" 2>/dev/null)
        [ -n "$rep" ] && { nohup /home/ubuntu/pnp_hard/search/find/autorep.sh $id >/dev/null 2>&1 & echo "$(date -u +%H:%M) AUTO $id: representation step, auto-prover started" >> /home/ubuntu/pnp_hard/search/filler.log; }
        neg=$(python3 /home/ubuntu/pnp_hard/search/find/parse_rep.py --neg "$(python3 -c "import json;print(json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/$id.json'))['gap']['statement'])")" 2>/dev/null)
        [ -n "$neg" ] && { nohup /home/ubuntu/pnp_hard/search/neg/autoneg.sh $id >/dev/null 2>&1 & echo "$(date -u +%H:%M) AUTO $id: NEG representation step ($neg), refutation pipeline started" >> /home/ubuntu/pnp_hard/search/filler.log; }
        if grep -qxF "$id" /home/ubuntu/pnp_hard/search/skip_ids.txt 2>/dev/null; then title="SKIPLIST"; fi   # steps already judged not worth a worker
        case "$title" in
          *"Side-five table "*" union and intersection gates"*)
            ns=$(ps -eo args | grep -c "^/bin/bash /home/ubuntu/pnp_hard/search/s5/autos5.sh")
            if [ "$ns" -lt 2 ]; then nohup /home/ubuntu/pnp_hard/search/s5/autos5.sh $id >> /home/ubuntu/pnp_hard/search/s5/autos5.err 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: side-five pipeline (s5/autos5.sh)" >> /home/ubuntu/pnp_hard/search/filler.log
            else nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 other >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: side-five pipeline busy, release in 60 s" >> /home/ubuntu/pnp_hard/search/filler.log; fi ;;
          SKIPLIST)
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 missing_lemma >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: on skip list, release in 60 s" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *"Exploration. Produce mask "*" and its complement together"*|*"Exploration. Rule out a shared AND/OR circuit"*)
            # L-clb family: clb/autoclb.sh, at most 2 at once (SAT 10 min each), else release
            nc=$(ps -eo args | grep -c "^/bin/bash /home/ubuntu/pnp_hard/search/clb/autoclb.sh")
            if [ "$nc" -lt 2 ]; then nohup /home/ubuntu/pnp_hard/search/clb/autoclb.sh $id >> /home/ubuntu/pnp_hard/search/clb/autoclb.err 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: L-clb pipeline (clb/autoclb.sh)" >> /home/ubuntu/pnp_hard/search/filler.log
            else nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 other >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: L-clb pipeline busy, release in 60 s" >> /home/ubuntu/pnp_hard/search/filler.log; fi ;;
          *"hree ordered outputs "*" exceed "*" gates at a "*"-NOT limit"*)
            nohup /home/ubuntu/pnp_hard/search/ord3/autoexceed.sh $id >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: ordered-outputs lower bound (ord3 exceed)" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *"hree ordered outputs "*" fit "*" gates with at most "*" NOTs"*)
            nohup /home/ubuntu/pnp_hard/search/ord3/autoord3.sh $id >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: ordered-outputs witness, exhaustive search (ord3)" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *"Table 2: for the monotone six-input f with table"*)
            # at most 2 Table 2 rows in the pipeline at once (each compile ~6 GB), release the rest
            t2=$(ps -eo args | grep -c "^/bin/bash /home/ubuntu/pnp_hard/search/table2/autot2.sh")
            if [ -f /home/ubuntu/pnp_hard/search/table2/T2_ON ] && [ "$t2" -lt 1 ]; then nohup /home/ubuntu/pnp_hard/search/table2/autot2.sh $id >> /home/ubuntu/pnp_hard/search/table2/runs/autot2.err 2>&1 &   # T2_ON switch file
              echo "$(date -u +%H:%M) AUTO $id: Table 2 row, certificate pipeline (table2/autot2.sh)" >> /home/ubuntu/pnp_hard/search/filler.log
            else nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 other >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: Table 2 row, pipeline busy ($t2), release in 60 s" >> /home/ubuntu/pnp_hard/search/filler.log; fi ;;
          *"It is false that: A step toward: Petersen graph: no circuit"*)
            if [ -z "$wasseen" ] && python3 -c "import json,sys;s=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/$id.json'))['gap']['statement'];sys.exit(0 if 'Bool.true), ((' in s else 1)"; then
              nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 1500 missing_lemma >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) TRIAGE $id level=warmup :: Petersen negation with a SAMPLE list (witness may exist)" >> /home/ubuntu/pnp_hard/search/filler.log
            else
              nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 90 missing_lemma >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: Petersen full-function negation (would refute the parent bound), release in 90 s" >> /home/ubuntu/pnp_hard/search/filler.log
            fi ;;
          *"Perfect matching on a 3 by 3 graph: "*"normal-form circuit"*)
            nohup /home/ubuntu/pnp_hard/search/pm3nf/autopm3.sh $id >/dev/null 2>&1 &
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 3000 missing_lemma >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: PM3 normal-form shard, pm3_lower pipeline started" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *"7-cycle edges, 10 fan-in-2 AND/OR/NOT gates: some circuit reads x_0 only via an OR at gate "*)
            gw=$(echo "$title" | sed -nE 's/.*via an OR at gate ([0-9]+) with wire ([0-9]+),.*/\1 \2/p')
            if [ -n "$gw" ]; then nohup /home/ubuntu/pnp_hard/search/t29839/autoshard.sh $id $gw >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: 7-cycle shard ($gw), exact search started" >> /home/ubuntu/pnp_hard/search/filler.log; fi
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 1400 missing_lemma >/dev/null 2>&1 & ;;
          *"At fan-in two, one NOT gate saves nothing on edges "*)
            # one at a time (generation up to ~90 min, compile up to 13 GB); otherwise release
            on=$(ps -eo args | grep -c "^/bin/bash /home/ubuntu/pnp_hard/search/onenot/autoonenot.sh")
            if [ "$on" -lt 1 ]; then nohup /home/ubuntu/pnp_hard/search/onenot/autoonenot.sh $id >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: one-NOT-saves-nothing generator (onenot/autoonenot.sh)" >> /home/ubuntu/pnp_hard/search/filler.log
            else nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 other >/dev/null 2>&1 &
              echo "$(date -u +%H:%M) AUTO $id: one-NOT pipeline busy, release in 60 s" >> /home/ubuntu/pnp_hard/search/filler.log; fi ;;
          *"It is false that: A step toward: Graphs with no cycle shorter than 5"*|*"It is false that: A step toward: Cubic piece"*|*"It is false that: A step toward: Graphs without a 4-cycle: every circuit"*|*"It is false that: A step toward: The whole open case with a cleaner hypothesis"*|*"It is false that: A step toward: Conjecture: circuits of AND and OR gates for the edge function of a graph with no cycle shorter than 5"*|*"It is false that: A step toward: On graphs with no triangle and no 4-cycle, some least"*|*"It is false that: A step toward: 4-cycle-free bipartite incidence"*|*"one NOT gate saves nothing on edges"*|*"Can one NOT gate shorten edge detection"*|*"7-cycle edges, 10 fan-in-2 AND/OR/NOT gates: no circuit"*|*"Fano plane: "*|*"lane of order 3"*|*"rder 3 plane"*|*"rder-3 plane"*|*"plane of order 4"*|*"plane of order q"*|*"graph G11"*)
            lvl=$(python3 -c "import json;d=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/$id.json'));print(d.get('lease',{}).get('terms',{}).get('level') or d['gap'].get('level'))" 2>/dev/null)
            dl=90; [ "$lvl" = hard ] || [ "$lvl" = open ] && dl=1260
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id $dl missing_lemma >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: research family (planes/G11), level $lvl, release in $dl s" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *" - False: "*)
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id 60 >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: False-side row, release in 2 min" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          *)
            lvl=$(python3 -c "import json;d=json.load(open('/home/ubuntu/pnp_hard/pequalnp-proofs/.pnp/$id.json'));print(d.get('lease',{}).get('terms',{}).get('level') or d['gap'].get('level'))" 2>/dev/null)
            case "$id" in L-lib-*) wasseen="";; esac   # library steps: always triage, even when re-dealt
            grep -qxF "$id" /home/ubuntu/pnp_hard/search/candidates.txt 2>/dev/null && wasseen=""
            if [ -n "$neg" ]; then dl=3500; elif [ -n "$rep" ]; then dl=420; elif [ -n "$wasseen" ]; then dl=60
            else dl=1500; echo "$(date -u +%H:%M) TRIAGE $id level=$lvl :: $(echo "$title" | cut -c12-200)" >> /home/ubuntu/pnp_hard/search/filler.log; fi
            rr=missing_lemma; [ -z "$rep" ] && [ -n "$wasseen" ] && rr=other
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id $dl $rr >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: level $lvl, auto-release in $dl s unless triaged" >> /home/ubuntu/pnp_hard/search/filler.log ;;
          ZZZ_UNUSED)
            nohup /home/ubuntu/pnp_hard/search/delayed_release.sh $id >/dev/null 2>&1 &
            echo "$(date -u +%H:%M) AUTO $id: False-side row, release in 5 min" >> /home/ubuntu/pnp_hard/search/filler.log ;;
        esac
        break
      fi
      sleep 5
    done
  fi
  sleep 15
done
