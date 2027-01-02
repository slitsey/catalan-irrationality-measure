#!/bin/bash
# Aggregation, certificate, negative controls, coverage check.  Run after every submitted task has finished.
# (31 Dec 22:32: option B files, Nx = 1024 coarse covers, refinement covers, C5 windings on the K8 tori, coverage.py)
PY=C:/Users/seanl/AppData/Local/Programs/Python/Python313/python.exe
D="C:/Users/seanl/Documents/Codex/2026-10-11/plea/outputs/Compatibility programme/feigenbaum-probe-2026-12-13/program/PERIOD-TWO-CERT-2026-12-31"
C="$D/code"; O="$D/out"; T="$O/torus"; F="$O/final"; NV="$D/data/nv"; SH="$D/data/pred_shape.npy"; SP="$D/data/pred_spec.npy"
mkdir -p "$F"
cd "$C"
r() { local name=$1; shift; "$PY" -I "$@" > "$F/$name.log" 2>&1; echo "$name exit $?" | tee -a "$F/exits.txt"; }
: > "$F/exits.txt"
BASE=("$T"/base16_*.jsonl --xi "$T/xiw_base.jsonl" --refine "$T"/basefine_*.jsonl)
EZ=("$T"/envzw_*.jsonl --xi "$T/xiw_envzw.jsonl" --refineF 2 "$T"/envzwf2_*.jsonl --refineF 4 "$T"/envzwf4_*.jsonl --refineF 8 "$T"/envzwf8_*.jsonl)
EX=("$T"/envx16_*.jsonl --xi "$T/xiw_envx.jsonl" --refineF 8 "$T"/envxref_*.jsonl "$T"/envxrefm_*.jsonl --refineF 16 "$T"/envxf4_*.jsonl "$T"/envxf5_*.jsonl)
RZ=("$T"/resw_*.jsonl); ls "$T"/reswref_*.jsonl >/dev/null 2>&1 && RZ+=(--refineF 4 "$T"/reswref_*.jsonl)
RX=("$T"/resx16_*.jsonl --refineF 4 "$T"/resxref_*.jsonl)
r agg_base agg_torus.py base "$F/agg_base.json" "${BASE[@]}" --refineF 2 "$T"/baseref_*.jsonl --refineF 2 "$T"/basef4_*.jsonl
r agg_envz agg_torus.py envz "$F/agg_envz.json" "${EZ[@]}"
r agg_envx agg_torus.py envx "$F/agg_envx.json" "${EX[@]}"
r agg_resz agg_torus.py resz "$F/agg_resz.json" "${RZ[@]}"
r agg_resx agg_torus.py resx "$F/agg_resx.json" "${RX[@]}"
cat > "$F/config.json" <<EOC
{"torus_agg": "$F/agg_base.json", "contour": "$O/contour.json", "match": "$O/match.json",
 "shape": "$SH", "spec": "$SP",
 "env_z": "$F/agg_envz.json", "env_x": "$F/agg_envx.json", "res_z": "$F/agg_resz.json", "res_x": "$F/agg_resx.json",
 "resF": ["$O/res/F_*.txt", "$O/res/F16o_*.txt"], "resG": ["$O/res/G_*.txt", "$O/res/G8o_*.txt"],
 "inv": ["$O/inv/*.jsonl"], "inv_uc": ["$O/inv_uc/*.jsonl"], "cfit": "$D/data/cfit.npy",
 "b_inv": "1.010", "delta_x": "1.04", "n_x": 640, "b_res_z": "1.01", "b_res_x": "1.12"}
EOC
r cert cert_agg.py "$F/config.json" "$F/cert.json"
# negative controls: each must exit 1
r neg_cert cert_agg.py "$F/config.json" "$F/cert_neg.json" neg
r neg_agg_base agg_torus.py base "$F/agg_base_neg.json" neg "${BASE[@]}" --refineF 2 "$T"/baseref_*.jsonl --refineF 2 "$T"/basef4_*.jsonl
r neg_wind_base agg_torus.py base "$F/agg_negwind.json" negwind "${BASE[@]}" --refineF 2 "$T"/baseref_*.jsonl --refineF 2 "$T"/basef4_*.jsonl
r neg_agg_envz agg_torus.py envz "$F/agg_envz_neg.json" neg "${EZ[@]}"
r neg_agg_resz agg_torus.py resz "$F/agg_resz_neg.json" neg "${RZ[@]}"
r neg_resF res_check.py F 16384 1536 3001 3004 "$SH" "$SP" 640 "$F/neg_resF.txt" 1 1$(printf '0%.0s' $(seq 1 70)) 240 "$NV/g16_shape" "$NV/g16_spec" 1 2
r neg_resG res_check.py G 8192 1024 1001 1004 "$SH" "$SP" 640 "$F/neg_resG.txt" 1 1$(printf '0%.0s' $(seq 1 70)) 144 "$NV/g16_shape" "$NV/g16_spec" 2 2
r mk_neg_res_torus torus.py "$SH" "$SP" 640 4096 1024 2048 2049 "$F/neg_res_torus.jsonl" rz=101101/100000 res=1 resneg=1 nvx="$NV/g4w_shape" nvz="$NV/g4w_spec" nvstep=1 nvoff=0
r neg_contour contour.py "$SH" 640 65536 "$F/contour_neg.json" neg
r neg_match match.py "$SH" "$SP" 640 "$D/data/tip-series.txt" "$D/data/spec-series.txt" "$F/match_neg.json" 16384 neg
r mk_neg_inv inv_check.py "$SH" "$SP" 640 "$D/data/cvals" 1000 1001 "$F/inv_neg.jsonl" 640 neg "$NV/g16_shape" "$NV/g16_spec" 4
r coverage coverage.py "$F" "$F/coverage.json"
echo FINALIZE_DONE
