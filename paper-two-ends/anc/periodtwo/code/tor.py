"""Aggregate torus-pass output (JSON lines) into global bounds: max of upper bounds, min of lower bounds."""
import json, glob


def load(paths):
    agg, arcs = {}, []
    for pth in paths:
        for line in open(pth):
            d = json.loads(line)
            if 'k' not in d:
                continue
            arcs.append(d)
            for k, v in d.items():
                if not isinstance(v, (int, float)) or k == 'k':
                    continue
                low = k.endswith('_min') or k.startswith('Re_') or k == 'abs_w_minus_1'   # audit F1
                if k not in agg:
                    agg[k] = v
                else:
                    agg[k] = min(agg[k], v) if low else max(agg[k], v)
    return agg, arcs
