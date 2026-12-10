module

public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Gas
public import CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor.Segment

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor
open Set Filter MeasureTheory
open CatalanCore.Uniform.Decay.Class
open scoped ENNReal BigOperators Classical

/-- The polynomial factor costs arbitrarily little on the n² scale, uniformly
in all fixed atoms and their nonnegative weights. Only moving contour particles
carry the factor. This is directly compatible with mixed-source enumeration. -/
theorem unitGasTerm_factor_eventually (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) (K p : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ k : ℕ,∀ w : Site → ℝ,(∀ s,0≤w s) →
      ∀ S : Finset Site,k+S.card≤K*n →
      (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst
        (fun s=>Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) w S u)*
        (∏ j,ENNReal.ofReal ((1+‖(u j).1‖)^p)) ∂Measure.pi (fun _=>Γ.measure))≤
      ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2))*
        (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst
          (fun s=>Real.exp (-(n:ℝ)*(ep D).gasV pt 0 s)) w S u) ∂Measure.pi (fun _=>Γ.measure)) := by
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
  have hbudget := factor_budget_eventually A J K p hA hJ (Nat.cast_nonneg _) hε
  filter_upwards [hpoly,hbudget] with n hn hbn k w hw S hcount
  have hB : 0≤(1+A*(n:ℝ))^p+J := by
    have hA0 : 0≤A := by linarith
    positivity
  have hh := unitGasTerm_polynomial_factor (reflectedContour γ).measure Prod.fst measurable_fst
    V (continuumField_continuous D pt) n K p _ hB hn k w hw S hcount
  have hk : (k:ℝ)≤(K:ℝ)*n := by
    have hh : k≤K*n := (Nat.le_add_right k S.card).trans hcount
    exact_mod_cast hh
  have hc : (ENNReal.ofReal ((1+A*(n:ℝ))^p+J))^k≤ENNReal.ofReal (Real.exp (ε*(n:ℝ)^2)) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hbn k hk)
  have hm := mul_le_mul hc (le_refl (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst
    (fun s=>Real.exp (-(n:ℝ)*V s.1)) w S u) ∂Measure.pi (fun _=>(reflectedContour γ).measure))) bot_le bot_le
  have hfinal := hh.trans hm
  simpa only [gasV_eq,continuumField,V] using hfinal

#print axioms unitGasTerm_factor_eventually
end CatalanCore.Uniform.Decay.Machine.Lowner.FarFactor

