#!/bin/bash
# usage: scan.sh ID T  -> runs t2.py, writes scan/ID.log
mkdir -p scan
timeout 900 /home/ubuntu/pnp_hard/venv/bin/python -I t2.py $2 2>&1 | grep -v Warning > scan/$1.log
