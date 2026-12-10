module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Gaps
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2Data

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.ClosedProbeDensity

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2

open CatalanCore.Uniform.Decay.Machine.Lowner.Row2

noncomputable def nodeDensity (t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then 1 else if 1 < t ∧ t < (Numbers.e : ℝ) then 1 / 2 else 0

/-- Values at the finite charge set are fixed to zero, without changing the measure. -/
noncomputable def density (j t : ℝ) : ℝ :=
  if t = -(Numbers.g : ℝ) ∨ t = 0 ∨ t = 1 ∨ t = (Numbers.e : ℝ) then 0 else
    1 - (if t < j then -(1 + rightWeight charges t) else 1 + rightWeight charges t) + nodeDensity t

/-- The residue rule proves nonnegativity of the entire prospective real density. -/
theorem density_nonnegative {j : ℝ} (hj : j < -(Numbers.g : ℝ)) (t : ℝ) : 0 ≤ density j t := by
  have h := ClosedProbe.density_nonnegative
    (by norm_num [Numbers.g] : (0:ℝ) < Numbers.g)
    (by norm_num [Numbers.e,Numbers.c] : (1:ℝ) < Numbers.e) hj t
  simpa only [ClosedProbe.density,ClosedProbe.charges,ClosedProbe.nodeDensity,
    density,charges,nodeDensity] using h
#print axioms density_nonnegative

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Row2


