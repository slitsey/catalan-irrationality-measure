module

public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Continuation
public import CatalanCore.Uniform.Decay.Machine.TrialBall

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology Complex CatalanCore.Decay.ComplexEnergy

theorem logPotential_conjugate (μ : Measure ℂ)
    (href : Measure.map (starRingEnd ℂ) μ = μ) (z : ℂ) :
    logPotential μ ((starRingEnd ℂ) z) = logPotential μ z := by
  unfold logPotential
  conv_lhs => rw [← href]
  rw [integral_map (by fun_prop : Measurable (starRingEnd ℂ)).aemeasurable
    (by fun_prop : Measurable (fun s : ℂ => Real.log ‖(starRingEnd ℂ) z - s‖)).aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by
    change Real.log ‖(starRingEnd ℂ) z - (starRingEnd ℂ) s‖ = Real.log ‖z - s‖
    rw [← map_sub, Complex.norm_conj]

/-- The primitive determines the potential from its derivative and vertical
normalization. No connectedness of the complement of the carrier is assumed. -/
theorem potential_of_derivative (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {K : Set ℂ} (hK : IsClosed K) {R : ℝ} (hR : 0 ≤ R)
    (hμR : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hνR : ∀ᵐ s ∂ν, ‖s‖ ≤ R)
    (hμK : ∀ᵐ s ∂μ, s ∈ K) (hνK : ∀ᵐ s ∂ν, s ∈ K)
    (hm : μ.real univ = ν.real univ)
    (hμc : Continuous (logPotential μ)) (hνc : Continuous (logPotential ν))
    (hμref : Measure.map (starRingEnd ℂ) μ = μ)
    (hνref : Measure.map (starRingEnd ℂ) ν = ν)
    {u : ℂ → ℝ} (hu : Continuous u) (huref : ∀ z, u ((starRingEnd ℂ) z) = u z)
    {G : ℂ → ℂ} (hC : ∀ z ∉ K, G z = cauchyTransform μ z - cauchyTransform ν z)
    (hdu : ∀ z : ℂ, 0 < z.im → z ∉ K → HasFDerivAt u
      (reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (-2 * (G z + (Real.pi : ℂ) * I)))) z)
    (hc : Dense {x : ℝ | {y : ℝ | vertical x y ∈ K}.Countable}) {L : ℝ}
    (hnorm : ∀ x : ℝ, Tendsto (fun y => u (vertical x y) - 2 * Real.pi * y)
      atTop (𝓝 (-2 * L))) :
    ∀ z : ℂ, u z = 2 * Real.pi * |z.im| -
      2 * (logPotential μ z - logPotential ν z) - 2 * L := by
  let g : ℂ → ℝ := fun z => u z - 2 * Real.pi * z.im +
    2 * (logPotential μ z - logPotential ν z) + 2 * L
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hgd : ∀ z : ℂ, 0 < z.im → z ∉ K → HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) z := by
    intro z hz hzk
    have hp := hasFDerivAt_logPotential μ hμR hμK hK hzk
    have hn := hasFDerivAt_logPotential ν hνR hνK hK hzk
    have hi := (imCLM.hasFDerivAt (x := z)).const_mul (2 * Real.pi)
    have hd := (((hdu z hz hzk).sub hi).add ((hp.sub hn).const_mul 2)).add_const (2 * L)
    refine hd.congr_fderiv ?_
    ext w
    simp [hC z hzk, ContinuousLinearMap.mul_apply', Complex.mul_re, Complex.mul_im]
    ring
  have hginf : ∀ x : ℝ, Tendsto (fun y => g (vertical x y)) atTop (𝓝 0) := by
    intro x
    have hz : Tendsto (fun y : ℝ => ‖vertical x y‖) atTop atTop :=
      tendsto_atTop_mono (fun y => (le_abs_self y).trans (by simpa using abs_im_le_norm (vertical x y))) tendsto_id
    have hp := signed_logPotential_tendsto μ ν hR hμR hνR hm (vertical x) hz
    have hl := ((hnorm x).add (hp.const_mul 2)).add_const (2 * L)
    simpa [g] using hl
  have hupp := upper_zero_of_vertical hK hgc hgd hc hginf
  let ga : ℂ → ℝ := fun z => u z - 2 * Real.pi * |z.im| +
    2 * (logPotential μ z - logPotential ν z) + 2 * L
  have hgac : Continuous ga := by dsimp [ga]; fun_prop
  have hgaup : ∀ z : ℂ, 0 < z.im → ga z = 0 := by
    intro z hz
    simpa only [ga, g, abs_of_pos hz] using hupp z hz
  have hgaref : ∀ z : ℂ, ga ((starRingEnd ℂ) z) = ga z := by
    intro z
    simp only [ga, huref, logPotential_conjugate μ hμref, logPotential_conjugate ν hνref,
      Complex.conj_im, abs_neg]
  have hall := global_zero_of_upper hgac hgaup hgaref
  intro z
  have he := hall z
  dsimp [ga] at he
  linarith

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.potential_of_derivative
