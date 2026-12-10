module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Meet
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Geometry
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Joukowski

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

theorem hasDerivAt_z₂_upper {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt Beta.z₂ (Beta.z₂ z / Beta.sq z) z := by
  have hm : z ≠ -1 := by intro h; simpa [h] using hz
  have hp : z ≠ 1 := by intro h; simpa [h] using hz
  have hs := Beta.sqUpper_ne_zero hm hp
  have hminus : -I * (z - 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hplus : -I * (z + 1) ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa using hz
  have hd := (hasDerivAt_id z).add (Beta.hasDerivAt_sqUpper hminus hplus hs)
  have hdz : HasDerivAt Beta.z₂ (1 + z / Beta.sqUpper z) z := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with w hw
    simp [Beta.z₂, Beta.sqUpper_eq_sq hw.le]
  have he : 1 + z / Beta.sqUpper z = Beta.z₂ z / Beta.sq z := by
    rw [Beta.sqUpper_eq_sq hz.le] at hs ⊢
    dsimp [Beta.z₂]
    field_simp
    <;> ring
  exact hdz.congr_deriv he

/-- The reciprocal-root primitive is the logarithm of minus the Joukowski root, without choosing a logarithm branch. -/
theorem exp_root_primitive {B : ℂ → ℂ}
    (hBc : ContinuousWithinAt B {z : ℂ | 0 ≤ z.im} (-1)) (hB0 : B (-1) = 0)
    (hBd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt B (1 / Beta.sq z) z) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → Beta.z₂ z = -Complex.exp (B z) := by
  let φ : ℂ → ℂ := fun z => Beta.z₂ z * Complex.exp (-B z) + 1
  have hzc : ContinuousWithinAt Beta.z₂ {z : ℂ | 0 ≤ z.im} (-1) := continuousOn_z₂_upper (-1) (by simp)
  have hφc : ContinuousWithinAt φ {z : ℂ | 0 ≤ z.im} (-1) := by
    exact (hzc.mul (hBc.neg.cexp)).add continuousWithinAt_const
  have hφ0 : φ (-1) = 0 := by norm_num [φ, hB0, Beta.z₂, Beta.sq]
  have hφd : ∀ᶠ z in 𝓝 (-1 : ℂ), 0 < z.im → HasDerivAt φ 0 z := by
    filter_upwards [hBd] with z hB
    intro him
    have hd := ((hasDerivAt_z₂_upper him).mul ((hB him).neg.cexp)).add_const 1
    convert hd using 1 <;> simp [φ, Pi.mul_def, Pi.add_def] <;> ring
  have he := phase_of_meet_witness (e := (-1 : ℝ))
    (a := fun _ => 0) (b := fun _ => 0) (y := fun _ => 0) (y' := fun _ => 0)
    analyticAt_const (Eventually.of_forall fun _ _ => by simp)
    (by simpa using hφc) (by simpa using hφ0) (by simpa using hφd)
  simp only [Complex.ofReal_neg, Complex.ofReal_one] at he
  filter_upwards [he] with z hz
  intro him
  have hzero : φ z = 0 := by simpa [localPhase, primitiveCoefficient, kernel] using hz him
  have hprod : Beta.z₂ z * Complex.exp (-B z) = -1 := by dsimp [φ] at hzero; linear_combination hzero
  have hh := congrArg (fun v : ℂ => v * Complex.exp (B z)) hprod
  simpa [Complex.exp_neg, Complex.exp_ne_zero, mul_assoc] using hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
