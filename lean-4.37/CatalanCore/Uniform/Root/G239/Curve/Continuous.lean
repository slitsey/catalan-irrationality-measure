module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

/-- Fixed points of uniform contractions vary continuously. This applies to
the quartic correction in a single fixed disc. -/
theorem continuousAt_of_fixed_points
    {T : Type*} [TopologicalSpace T] (F : T → ℂ → ℂ) (y : T → ℂ)
    (S : Set ℂ) (K : NNReal) (t0 : T) (hK : K < 1)
    (hLip : ∀ t, LipschitzOnWith K (F t) S)
    (hmem : ∀ t, y t ∈ S) (hfix : ∀ t, F t (y t) = y t)
    (hF : ContinuousAt (fun t => F t (y t0)) t0) : ContinuousAt y t0 := by
  have hlt : (K : ℝ) < 1 := by exact_mod_cast hK
  have hpos : 0 < 1 - (K : ℝ) := sub_pos.mpr hlt
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hev := (Metric.tendsto_nhds.mp hF.tendsto) (ε * (1 - (K : ℝ)))
    (mul_pos hε hpos)
  filter_upwards [hev] with t ht
  have hdist := (hLip t).dist_le_mul (y t) (hmem t) (y t0) (hmem t0)
  rw [hfix t] at hdist
  have htri := dist_triangle (y t) (F t (y t0)) (y t0)
  rw [hfix t0] at ht
  nlinarith

#print axioms continuousAt_of_fixed_points

end CatalanCore.Uniform.Root.G239.Curve
