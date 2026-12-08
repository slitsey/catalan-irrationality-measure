module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path.Pieces

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.PathAux

open Set Filter Topology MeasureTheory
open BallArcAux
open scoped ENNReal

/-- The vertical-piece estimate also applies with the opposite orientation.
This unit-direction version includes both the upper ray and its reflection. -/
theorem unitRay_piece {u : ℂ → ℝ} (hu : Measurable u) {d : ℝ} (hd : 0 ≤ d)
    (p : ContourPath) (b v : ℂ) (hv : ‖v‖ = 1) (c A : ℝ) (hc : 0 < c)
    (hγ : p.γ = fun t : ℝ => b + (t : ℂ)*v)
    (hgap : ∀ t ∈ p.J, c * |t| - A ≤ u (p.γ t)) :
    Integrable (weight u d) p.measure := by
  classical
  by_cases htame : p.Tame
  · have hder : ∀ t, deriv p.γ t = v := by
      intro t
      rw [hγ]
      have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add b
      simpa using h.deriv
    have hmeasure : p.measure = (volume.restrict p.J).map p.site := by
      simp only [ContourPath.measure, if_pos htame, hder, hv, ENNReal.ofReal_one,
        withDensity_const, one_smul]
    rw [hmeasure]
    have hsite : AEMeasurable p.site (volume.restrict p.J) :=
      p.aemeasurable_site htame.2.1 (by exact Measure.AbsolutelyContinuous.rfl)
    have hw : Measurable (weight u d) :=
      (Real.measurable_exp.comp (hu.comp measurable_fst).neg).mul
        ((measurable_const.add measurable_fst.norm).pow_const d)
    apply (integrable_map_measure hw.aestronglyMeasurable hsite).2
    have hmajor := (integrable_exponential_weight hc hd).const_mul
      (Real.exp A * (1 + ‖b‖)^d)
    refine hmajor.integrableOn.mono' (hw.comp_aemeasurable hsite).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) htame.1] with t ht
    have hnorm : ‖p.γ t‖ ≤ ‖b‖ + |t| := by
      rw [hγ]
      simpa only [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs] using norm_add_le b ((t : ℂ)*v)
    have hp : (1 + ‖p.γ t‖)^d ≤ (1+‖b‖)^d * (1+|t|)^d := by
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1+‖b‖) (by positivity : (0 : ℝ) ≤ 1+|t|)]
      apply Real.rpow_le_rpow (by positivity) _ hd
      nlinarith [mul_nonneg (norm_nonneg b) (abs_nonneg t)]
    have he : Real.exp (-u (p.γ t)) ≤ Real.exp A * Real.exp (-c * |t|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hgap t ht])
    change ‖Real.exp (-u (p.γ t)) * (1+‖p.γ t‖)^d‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul he hp (by positivity) (by positivity)).trans_eq (by ring)
  · simp only [ContourPath.measure, if_neg htame]
    exact integrable_zero_measure

end CatalanCore.Uniform.Decay.Machine.Lowner.PathAux
