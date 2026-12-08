module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Conclusions
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
open CatalanCore.Uniform.Decay.Machine.Lowner.Row2
open Set

/-- This has exactly the probe-max type consumed by Curve.PhysicalData. -/
 theorem energy_probe_max (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 1) :
    Energy.row2U v t ≤ Energy.row2U v v.s := by
  simpa only [Energy.row2U,Energy.row2Charges,charges] using probe_max v hn hb t

/-- A single finite maximum value controls the whole probe interval. -/
 theorem probe_bound (v : Numbers.Values) (hn : Numbers.AlgebraicN1 v)
    (hb : Numbers.Box v) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    2*Energy.row2U v t ≤ (80129:ℝ)/10000 := by
  have hm := energy_probe_max v hn hb t ht
  have hs := Value.twice_U_upper v hb
  linarith

#print axioms energy_probe_max
#print axioms probe_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2
