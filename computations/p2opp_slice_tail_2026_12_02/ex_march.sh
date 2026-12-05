#!/bin/bash
# Corrected-model (P2OPP_MODEL=ex) psi-march, link 0, centre twist, c from results/k3/$TAG/lin.npz.
# Resumable: state in $R/ex_state (covered upper end HI).  Per step: S-fixed transport of the code-model c68 dual (psi_cover2 with that dual);
# if it does not join, ADMM (psi_admm2) at psi = HI + OFF warm from the nearest code dual, then psi_cover2 from the new dual.  Stops on first FAIL.
# Log $R/ex_march.log, one line per step:
#   <ISO> OK psi=<P> mode=<transport|admm> covered [<lo>,<hi>] cpu=<s> rss=<MiB>
#   <ISO> FAIL psi=<P> mode=<...> reason=<...> cpu=<s> rss=<MiB>
#   <ISO> DONE hi=<hi>
# usage: nohup ./ex_march.sh TAG [BUDGET] [OFF] &   (jobs via run_capped.sh: 1 GiB AS, <=20 CPU-min, nice 19, 1 thread)
TAG=${1:-ex_c715}; B=${2:-600}; OFF=${3:-0.016}
export P2OPP_MODEL=ex
D=$(cd "$(dirname "$0")" && pwd); cd $D; R=results/k3/$TAG; ML=$R/ex_march.log; ST=$R/ex_state; CR=results/k3/c68; L=results/logs
PYS=/workspace/ym_tmgap_2026-11-15/venv2/bin/python3
echo $$ > $R/ex_march.pid
cost() {  # sum CPU (s) and max RSS (MiB) over run_capped .res files given
  python3 - "$@" <<'PY'
import sys,re
cpu=0; rss=0
for f in sys.argv[1:]:
    try: lines=open(f).read().splitlines()
    except Exception: continue
    c=0
    for l in lines:
        m=re.search(r'rssKB=(\d+) cpu=(\S+)', l)
        if m:
            rss=max(rss,int(m.group(1))); t=m.group(2).replace('-',':').split(':'); s=0
            for x in t: s=s*60+float(x)
            c=max(c,s)
    cpu+=c
print(f"cpu={cpu:.0f} rss={rss/1024:.0f}")
PY
}
jget() { python3 -c "import json,sys; j=json.load(open('$1')); print($2)" 2>/dev/null; }
if [ ! -f $R/psi_lip.json ]; then
  echo "$(date -Is) lip start" >> $ML
  ./run_capped.sh ex_lip_$TAG psi_lip.py $TAG
  [ -f $R/psi_lip.json ] || { echo "$(date -Is) FAIL psi=- mode=lip reason=no_psi_lip $(cost $L/ex_lip_$TAG.res)" >> $ML; exit 1; }
  echo "$(date -Is) lip Lambda_F=$(jget $R/psi_lip.json "j['Lambda_F']") $(cost $L/ex_lip_$TAG.res)" >> $ML
fi
if [ ! -f $ST ]; then   # step 0: psi = 0 (slice point) from the code-model psi=0 block dual
  ./run_capped.sh ex_T0_$TAG psi_cover.py $TAG 0.05
  COV=$(jget $R/psi_cover.json "j['certified_psi_interval'][1]")
  if [ -n "$COV" ] && awk "BEGIN{exit !($COV > 0)}"; then
    echo "$(date -Is) OK psi=0 mode=transport covered [0,$COV] $(cost $L/ex_T0_$TAG.res)" >> $ML; echo $COV > $ST
  else
    rm -f $R/psi_admm_0.0.npz
    ./run_capped.sh ex_A_${TAG}_0.0 psi_admm2.py $TAG 0.0 $B $CR/../c68/admm_ckpt.npz 4
    if [ "$(jget $R/psi_admm_0.0.json "j['certified']")" != True ]; then echo "$(date -Is) FAIL psi=0 mode=admm reason=admm_not_certified g_lower=$(jget $R/psi_admm_0.0.json "j['g_lower']") $(cost $L/ex_T0_$TAG.res $L/ex_A_${TAG}_0.0.res)" >> $ML; exit 1; fi
    ./run_capped.sh ex_C_${TAG}_0.0 psi_cover2.py $TAG 0.0 0.0 $R/psi_admm_0.0.npz
    NEW=$(jget $R/psi_cover2_0.0.json "j['interval'][1] if j['reached_low'] else 'X'")
    if [ -z "$NEW" ] || [ "$NEW" = X ] || awk "BEGIN{exit !($NEW <= 0)}"; then echo "$(date -Is) FAIL psi=0 mode=admm reason=cover new=$NEW $(cost $L/ex_T0_$TAG.res $L/ex_A_${TAG}_0.0.res $L/ex_C_${TAG}_0.0.res)" >> $ML; exit 1; fi
    echo "$(date -Is) OK psi=0 mode=admm covered [0,$NEW] $(cost $L/ex_T0_$TAG.res $L/ex_A_${TAG}_0.0.res $L/ex_C_${TAG}_0.0.res)" >> $ML; echo $NEW > $ST
  fi
fi
HI=$(cat $ST)
while awk "BEGIN{exit !($HI < 1.5707963)}"; do
  # code-model step whose certified interval contains HI (else first one above)
  read PK <<< $(python3 - $HI <<'PY'
import json,glob,sys
hi=float(sys.argv[1]); c=[]
for f in glob.glob('results/k3/c68/psi_cover2_*.json'):
    j=json.load(open(f)); c.append((float(j['psik']), j['interval']))
c.sort(); pick=[p for p,iv in c if iv[0] <= hi + 1e-12 < iv[1]] or [p for p,iv in c if p > hi] or [c[-1][0]]
print(pick[0])
PY
)
  N=ex_T_${TAG}_$PK; ./run_capped.sh $N psi_cover2.py $TAG $PK $HI $CR/psi_admm_$PK.npz
  [ -f $R/psi_cover2_$PK.json ] && mv $R/psi_cover2_$PK.json $R/psi_cover2T_$PK.json
  NEW=$(jget $R/psi_cover2T_$PK.json "j['interval'][1] if j['reached_low'] else 'X'")
  if [ -n "$NEW" ] && [ "$NEW" != X ] && awk "BEGIN{exit !($NEW > $HI)}"; then
    echo "$(date -Is) OK psi=$PK mode=transport covered [$HI,$NEW] $(cost $L/$N.res)" >> $ML; HI=$NEW; echo $HI > $ST; continue
  fi
  P=$(python3 -c "print(round(min($HI + $OFF, 1.5707963), 4))")
  W=$(python3 - $P <<'PY'
import glob,sys
p=float(sys.argv[1]); fs=glob.glob('results/k3/c68/psi_admm_*.npz')
print(min(fs, key=lambda f: abs(float(f.rsplit('_',1)[1][:-4]) - p)))
PY
)
  NA=ex_A_${TAG}_$P; NC=ex_C_${TAG}_$P; rm -f $R/psi_admm_$P.npz
  ./run_capped.sh $NA psi_admm2.py $TAG $P $B $W 4
  if [ "$(jget $R/psi_admm_$P.json "j['certified']")" != True ]; then
    echo "$(date -Is) FAIL psi=$P mode=admm reason=admm_not_certified g_lower=$(jget $R/psi_admm_$P.json "j['g_lower']") transport_new=$NEW warm=$W $(cost $L/$N.res $L/$NA.res)" >> $ML; exit 1; fi
  ./run_capped.sh $NC psi_cover2.py $TAG $P $HI $R/psi_admm_$P.npz
  NEW=$(jget $R/psi_cover2_$P.json "j['interval'][1] if j['reached_low'] else 'X'")
  if [ -z "$NEW" ] || [ "$NEW" = X ] || awk "BEGIN{exit !($NEW <= $HI)}"; then
    echo "$(date -Is) FAIL psi=$P mode=admm reason=cover new=$NEW $(cost $L/$N.res $L/$NA.res $L/$NC.res)" >> $ML; exit 1; fi
  echo "$(date -Is) OK psi=$P mode=admm covered [$HI,$NEW] $(cost $L/$N.res $L/$NA.res $L/$NC.res)" >> $ML
  rm -f $R/psi_C_$P.npy; HI=$NEW; echo $HI > $ST
done
echo "$(date -Is) DONE hi=$HI" >> $ML
