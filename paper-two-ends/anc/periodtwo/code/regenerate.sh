#!/bin/bash
# Regenerates the data of Computer-assisted Proposition C.10 from the shipped inputs in ../data
# (moving-frame.txt, trial-512-68.txt, predictor-768-80.npy).  Sequential form of the runs that produced
# the data; each loop may be split over processes by ranges of k or i.  The outputs are proposals: the
# checks never trust them and test every inequality on the stored exact data.  Compare the outputs with
# the SHA-256 hashes in ../../README.md.  PY is a Python with python-flint 0.9.0 and NumPy 2.2.4.
set -e
PY=${PY:-python}
C=$(cd "$(dirname "$0")" && pwd); D="$C/../data"
mkdir -p "$D/nodes4096" "$D/nodes8192" "$D/fitparts" "$D/iprop" "$D/cvals" "$D/nv"

# 1. node solutions on the 4096 grid at radius 1.001 (float predictor seeds)
$PY -I "$C/solve.py" 4096 1.001 640 1280 0 2049 "$D/nodes4096" 288
# 2. polynomial predictor from the 4096-grid nodes (z-degree < 4096), used as seeds for pass 2
$PY -I "$C/fit.py" "$D/nodes4096" 4096 1.001 640 "$D/fitparts/seed" 0 6406 4096
$PY -I "$C/fit.py" merge "$D/seed4096" 640 "$D"/fitparts/seed_part_*.npy
# 3. the odd nodes of the 8192 grid (the even nodes are the 4096-grid nodes: node_{2k} = node_k)
for k in $(seq 0 2048); do cp "$D/nodes4096/node_$k.txt" "$D/nodes8192/node_$((2*k)).txt"; done
$PY -I "$C/solve.py" 8192 1.001 640 1280 0 4097 "$D/nodes8192" 288 "$D/seed4096_shape.npy" "$D/seed4096_spec.npy"
# 4. the predictors pred_shape.npy and pred_spec.npy (z-degree < 6144)
rm -f "$D"/fitparts/pred_*
$PY -I "$C/fit.py" "$D/nodes8192" 8192 1.001 640 "$D/fitparts/pred" 0 6406 6144
$PY -I "$C/fit.py" merge "$D/pred" 640 "$D"/fitparts/pred_part_*.npy
# 5. right-inverse proposals at the 4096 nodes, their polynomial fit cfit.npy, and its node values
$PY -I "$C/inv_prop.py" "$D/nodes4096" 640 0 2049 "$D/iprop" 1024
$PY -I "$C/inv_fit.py" "$D/iprop" 3072 "$D/cfit.npy"
$PY -I "$C/inv_cval.py" "$D/cfit.npy" 0 78050 "$D/cvals/cv"
$PY -I "$C/inv_cval.py" merge "$D/cvals" "$D"/cvals/cv_*.npy
# 6. node values of the predictors on the parameter grids read by the checks (ball arithmetic)
nv() {  # name N radius [k0 k1]
  for pr in shape spec; do
    $PY -I "$C/nodevals.py" part "$D/pred_$pr.npy" "$2" "$3" 0 3203 "$D/nv/$1_$pr" 320 1 $4 $5
    $PY -I "$C/nodevals.py" merge "$D/nv/$1_$pr" "$2" 3203 "$D"/nv/$1_${pr}_*_limbs.npy
  done
}
nv g16 16384 1001/1000
nv g4z 4096 102102/100000
nv g8z 8192 1013012/1000000
nv g32 32768 1001/1000 0 1026
nv g4w 4096 101101/100000
nv g8w 8192 101101/100000
echo REGENERATED
