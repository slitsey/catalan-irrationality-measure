module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Height

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Filter Topology CatalanMeasure.Parametric

/-- Reflection of the lower half-plane into the upper half-plane. -/
def upperProjection (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I

theorem continuous_upperProjection : Continuous upperProjection := by
  unfold upperProjection
  fun_prop

theorem upperProjection_mem (z : ℂ) : upperProjection z ∈ upperDomain := by
  change 0 ≤ (upperProjection z).im
  simpa [upperProjection] using abs_nonneg z.im

theorem upperProjection_eq_real_iff (z : ℂ) (a : ℝ) :
    upperProjection z = (a : ℂ) ↔ z = (a : ℂ) := by
  constructor
  · intro hh
    have hr := congrArg Complex.re hh
    have hi := congrArg Complex.im hh
    apply Complex.ext
    · simpa [upperProjection] using hr
    · simpa [upperProjection, abs_eq_zero] using hi
  · intro hh
    subst z
    simp [upperProjection]

theorem upperProjection_eq_self {z : ℂ} (hz : 0 ≤ z.im) : upperProjection z = z := by
  apply Complex.ext <;> simp [upperProjection, abs_of_nonneg hz]

/-- The reflected height is continuous away from the three singular real points. -/
theorem reflected_height_continuousAt {P : Parameters} (C : Curve P) (z : ℂ)
    (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    ContinuousAt (fun w => C.height (upperProjection w)) z := by
  have hp0 : upperProjection z ≠ 0 := by
    intro hh
    exact h0 ((upperProjection_eq_real_iff z 0).mp (by simpa using hh))
  have hp1 : upperProjection z ≠ 1 := by
    intro hh
    exact h1 ((upperProjection_eq_real_iff z 1).mp (by simpa using hh))
  have hpm1 : upperProjection z ≠ -1 := by
    intro hh
    apply hm1
    simpa using (upperProjection_eq_real_iff z (-1)).mp (by simpa using hh)
  have hh := height_continuousWithin_upper C (upperProjection z) (upperProjection_mem z) hp0 hp1 hpm1
  have hp : Tendsto upperProjection (𝓝 z) (𝓝[upperDomain] (upperProjection z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuous_upperProjection.continuousAt, Eventually.of_forall upperProjection_mem⟩
  exact hh.tendsto.comp hp

/-- An open reflected height sublevel, with the singular points removed. -/
def heightDomain {P : Parameters} (C : Curve P) (r : ℝ) : Set ℂ :=
  {z | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ C.height (upperProjection z) < r}

theorem isOpen_heightDomain {P : Parameters} (C : Curve P) (r : ℝ) :
    IsOpen (heightDomain C r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hh := reflected_height_continuousAt C z hz.1 hz.2.1 hz.2.2.1
  filter_upwards [eventually_ne_nhds hz.1, eventually_ne_nhds hz.2.1,
    eventually_ne_nhds hz.2.2.1, hh.eventually (gt_mem_nhds hz.2.2.2)] with w hw0 hw1 hwm1 hw
  exact ⟨hw0, hw1, hwm1, hw⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof


