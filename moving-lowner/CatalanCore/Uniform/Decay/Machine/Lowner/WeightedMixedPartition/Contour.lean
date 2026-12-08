module
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition
open Set Filter MeasureTheory
open CatalanCore.Uniform.Decay.Class FarFactor
open scoped ENNReal BigOperators Classical

theorem contour_polynomial_cost (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) (K p : ℕ) :
    ∃ A : ℝ,1≤A ∧ ∃ J : ℝ,0≤J ∧ ∀ᶠ n : ℕ in atTop,
      ∀ P : Polynomial ℂ,P.natDegree≤K*n →
      (∫⁻ s,ENNReal.ofReal ((1+‖s.1‖)^p*polynomialField (continuumField D pt) n P s.1) ∂Γ.measure)≤
        ENNReal.ofReal ((1+A*(n:ℝ))^p+J)*
          ∫⁻ s,ENNReal.ofReal (polynomialField (continuumField D pt) n P s.1) ∂Γ.measure := by
  haveI := allowed_measure_sigmaFinite D pt Γ hΓ
  obtain ⟨d,hd⟩ := allowed_continuumField_coercive D pt Γ hΓ
  have hfinite := allowed_exp_norm_finite D pt Γ hΓ
  let J : ℝ := (∫⁻ s,ENNReal.ofReal (Real.exp (-‖s.1‖)) ∂Γ.measure).toReal
  have hJ : 0≤J := ENNReal.toReal_nonneg
  have hexp : (∫⁻ s,ENNReal.ofReal (Real.exp (-‖s.1‖)) ∂Γ.measure)≤ENNReal.ofReal J :=
    (ENNReal.ofReal_toReal hfinite.ne).symm.le
  obtain ⟨γ,hγ,hzero,hpos,hcone,⟨T,hT,b,hb,htail⟩,rfl⟩ := hΓ.2.2
  let V := continuumField D pt
  obtain ⟨M,hM⟩ := continuumField_segment_bounded D pt (b+Complex.I)
  let E : Set ℂ := {z | ∃ s∈(reflectedContour γ).support,s.1=z}
  have hsupport : ∀ᵐ s ∂(reflectedContour γ).measure,s.1∈E := by
    filter_upwards [(reflectedContour γ).measure_ae_support] with s hs
    exact ⟨s,hs,rfl⟩
  have hV : ∀ z∈E,2*Real.pi*‖z‖-0*Real.log (1+‖z‖)-d≤V z := by
    rintro z ⟨s,hs,rfl⟩
    simpa only [zero_mul,sub_zero] using hd s hs
  have hsegment (n : ℕ) (P : Polynomial ℂ) :
      ENNReal.ofReal (∫ t in Icc (0:ℝ) 1,polynomialField V n P ((b+Complex.I)+(t:ℂ)*Complex.I))≤
        ∫⁻ s,ENNReal.ofReal (polynomialField V n P s.1) ∂(reflectedContour γ).measure :=
    terminal_segment_le hγ hT b htail (polynomialField V n P)
      (polynomialField_continuous V (continuumField_continuous D pt) n P)
      (polynomialField_nonneg V n P)
  obtain ⟨A,hA,hpoly⟩ := polynomial_factor_lintegral_eventually
    (reflectedContour γ).measure Prod.fst measurable_fst E hsupport K p (b+Complex.I)
    (2*Real.pi) 0 d M J (by positivity) (le_refl 0) hJ V
    (continuumField_continuous D pt) hM hV hexp hsegment
  exact ⟨A,hA,J,hJ,hpoly⟩

#print axioms contour_polynomial_cost
end CatalanCore.Uniform.Decay.Machine.Lowner.WeightedMixedPartition
