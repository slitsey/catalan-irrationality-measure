module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Regular

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter MeasureTheory
open CatalanCore.Decay.ComplexEnergy
open CatalanCore.Uniform.Decay.Class

theorem potential_symmetric_of_map (μ : Measure ℂ) (hm : Measure.map (star : ℂ → ℂ) μ = μ) (z : ℂ) :
    potC μ (star z) = potC μ z := by
  unfold potC
  conv_lhs => rw [← hm]
  rw [integral_map (by fun_prop : Measurable (star : ℂ → ℂ)).aemeasurable
    (by fun_prop : Measurable (fun s : ℂ => Real.log ‖star z-s‖)).aestronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    change Real.log ‖star z-star s‖ = Real.log ‖z-s‖
    rw [← star_sub, norm_star]

theorem potential_symmetric_of_real (μ : Measure ℂ) (hr : ∀ᵐ s ∂μ, s.im = 0) (z : ℂ) :
    potC μ (star z) = potC μ z := by
  apply integral_congr_ae
  filter_upwards [hr] with s hs
  have he : star s = s := by apply Complex.ext <;> simp [Complex.star_def, hs]
  rw [← he, ← star_sub, norm_star, he]

theorem idealGap_symmetric (D : ClassDRationalDesign) (σ : Measure ℂ)
    (hσ : Measure.map (star : ℂ → ℂ) σ = σ) (L : ℝ) (z : ℂ) :
    idealGap D σ L (star z) = idealGap D σ L z := by
  unfold idealGap chargeField
  rw [potential_symmetric_of_map σ hσ, potential_symmetric_of_real D.nodeMeasure (nodes_real D)]
  simp only [Complex.star_def, Complex.conj_im, abs_neg]

theorem idealGap_continuous (D : ClassDRationalDesign) (σ : Measure ℂ) {b A : ℝ}
    (hσ : BallMajA σ b A 1) (L : ℝ) : Continuous (idealGap D σ L) := by
  obtain ⟨a, B, hν⟩ := nodes_ball D
  haveI := finite_of_ball hσ
  haveI := finite_of_ball hν
  have hp := BallMajA.continuous_potC hσ
  have hn := BallMajA.continuous_potC hν
  unfold idealGap chargeField
  fun_prop

/-- Construct all analytic escape hypotheses from the charge data. In particular
no expansion or vertical derivative hypothesis is an input. -/
theorem upperEscape_of_charge (D : ClassDRationalDesign) (σ : Measure ℂ) {b A : ℝ}
    (hσ : BallMajA σ b A 1) (hmass : σ.real univ = (D.blocks.totalMass : ℝ)) (L : ℝ)
    (hboundary : ∀ x : ℝ, idealGap D σ L (x : ℂ) ≤ 0) {K : Set ℂ}
    (hsupport : ∀ z ∈ σ.support, 0 < z.im → z ∈ K)
    (hzero : ∀ z ∈ K, idealGap D σ L z = 0) : UpperEscapeHypotheses (idealGap D σ L) := by
  obtain ⟨a, B, hν⟩ := nodes_ball D
  haveI := finite_of_ball hσ
  haveI := finite_of_ball hν
  let R := max b a
  have hR : 0 ≤ R := hσ.b_pos.le.trans (le_max_left _ _)
  have hσR : ∀ᵐ s ∂σ, ‖s‖ ≤ R := hσ.ae_mem.mono fun s hs => hs.trans (le_max_left _ _)
  have hνR : ∀ᵐ s ∂D.nodeMeasure, ‖s‖ ≤ R := hν.ae_mem.mono fun s hs => hs.trans (le_max_right _ _)
  have hc := idealGap_continuous D σ hσ L
  have ho : IsOpen (PositiveUpper (idealGap D σ L)) := EscapeAux.positiveUpper_open hc.continuousOn
  have hμU := positive_region_null σ hsupport hzero
  have hνU : D.nodeMeasure (PositiveUpper (idealGap D σ L)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [nodes_real D] with z hz
    intro hpos
    exact (ne_of_gt hpos.1) hz
  have hh := neutral_harmonic_on_null σ D.nodeMeasure hσ hν L ho
    (fun _ hz => hz.1) hμU hνU
  obtain ⟨r, hr, C, hC, he⟩ := neutral_expansion σ D.nodeMeasure hR hσR hνR
    (hmass.trans (nodes_mass D).symm) L
  refine ⟨hc.continuousOn, hh, hboundary, ⟨r,hr,C,hC,2*L,he⟩, ?_⟩
  exact neutral_vertical σ D.nodeMeasure hσR hνR L

#print axioms upperEscape_of_charge
#print axioms idealGap_symmetric

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
