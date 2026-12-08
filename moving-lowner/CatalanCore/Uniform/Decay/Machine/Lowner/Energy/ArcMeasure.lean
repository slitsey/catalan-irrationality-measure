module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Measure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

noncomputable def upperArc (γ : ℝ → ℂ) (a b : ℝ) : Measure ℂ :=
  ENNReal.ofReal (1/Real.pi) • (volume.restrict (Ioc a b)).map γ

noncomputable def arcPair (γ : ℝ → ℂ) (a b : ℝ) : Measure ℂ :=
  upperArc γ a b + (upperArc γ a b).map (starRingEnd ℂ)

theorem upperArc_im_integral {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : Measurable γ) (hab : a ≤ b)
    (hpos : ∀ t ∈ Ioc a b, 0 ≤ (γ t).im) :
    (∫ z, |z.im| ∂upperArc γ a b) = (1/Real.pi) * ∫ t in a..b, (γ t).im := by
  rw [upperArc, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/Real.pi), smul_eq_mul,
    integral_map hγ.aemeasurable Complex.continuous_im.abs.aestronglyMeasurable]
  rw [intervalIntegral.integral_of_le hab]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact abs_of_nonneg (hpos t ht)

theorem upperArc_im_integrable {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : Measurable γ) (hi : IntegrableOn (fun t => |(γ t).im|) (Ioc a b)) :
    Integrable (fun z : ℂ => |z.im|) (upperArc γ a b) := by
  unfold upperArc
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  rw [integrable_map_measure Complex.continuous_im.abs.aestronglyMeasurable hγ.aemeasurable]
  exact hi

theorem reflected_im_integral (μ : Measure ℂ) :
    (∫ z, |z.im| ∂μ.map (starRingEnd ℂ)) = ∫ z, |z.im| ∂μ := by
  rw [integral_map (by fun_prop) Complex.continuous_im.abs.aestronglyMeasurable]
  simp only [Complex.star_def, Complex.conj_im, abs_neg]

theorem arcPair_im_integral {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : Measurable γ) (hab : a ≤ b)
    (hi : IntegrableOn (fun t => |(γ t).im|) (Ioc a b))
    (hpos : ∀ t ∈ Ioc a b, 0 ≤ (γ t).im) :
    Real.pi * (∫ z, |z.im| ∂arcPair γ a b) = 2 * ∫ t in a..b, (γ t).im := by
  have hu := upperArc_im_integrable hγ hi
  have hr : Integrable (fun z : ℂ => |z.im|) ((upperArc γ a b).map (starRingEnd ℂ)) := by
    rw [integrable_map_measure Complex.continuous_im.abs.aestronglyMeasurable (by fun_prop)]
    have he : ((fun z : ℂ => |z.im|) ∘ (starRingEnd ℂ)) = fun z : ℂ => |z.im| := by
      funext z
      simp only [Function.comp_apply,Complex.conj_im,abs_neg]
    rw [he]
    exact hu
  rw [arcPair, integral_add_measure hu hr, reflected_im_integral,
    upperArc_im_integral hγ hab hpos]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Real-axis charge contributes zero to the strip moment. -/
theorem real_pieces_im_zero (s : List Piece)
    (hs : ∀ p ∈ s, 0 ≤ p.w ∧ p.lo ≤ p.hi) :
    (∫ z, |z.im| ∂pieceMeasure s) = 0 := by
  rw [integral_piece_list (by simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))) s hs]
  simp

theorem sigma_strip_moment {σ : Measure ℂ} [IsFiniteMeasure σ]
    {b A α a z : ℝ} {γ : ℝ → ℂ} {s : List Piece}
    (hσ : CatalanCore.Decay.ComplexEnergy.BallMajA σ b A α)
    (hs : σ = arcPair γ a z + pieceMeasure s)
    (hsv : ∀ p ∈ s, 0 ≤ p.w ∧ p.lo ≤ p.hi)
    (hγ : Measurable γ) (haz : a ≤ z)
    (hi : IntegrableOn (fun t => |(γ t).im|) (Ioc a z))
    (hpos : ∀ t ∈ Ioc a z, 0 ≤ (γ t).im) :
    Real.pi * (∫ q, |q.im| ∂σ) = 2 * ∫ t in a..z, (γ t).im := by
  have his := imag_integrable hσ
  rw [hs] at his
  rw [hs,integral_add_measure his.left_of_add_measure his.right_of_add_measure,
    real_pieces_im_zero s hsv,add_zero]
  exact arcPair_im_integral hγ haz hi hpos

#print axioms arcPair_im_integral
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
