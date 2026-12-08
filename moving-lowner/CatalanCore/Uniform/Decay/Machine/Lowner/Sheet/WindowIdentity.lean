module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Window

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric

namespace ShoreWindow
variable {L : AnalyticLeg} {t : ℝ} (S : ShoreWindow L t)

theorem off_range {τ : ℂ} (hτ : τ ∈ S.V) (hi : τ.im ≠ 0) : L.γ τ ∉ L.range := by
  rintro ⟨s, hs, he⟩
  change L.γ (s : ℂ) = L.γ τ at he
  have hs0 : s ≠ 0 := by intro h; subst s; exact (S.ends τ hτ).1 he.symm
  have hs1 : s ≠ 1 := by intro h; subst s; exact (S.ends τ hτ).2 he.symm
  have harc : L.γ τ ∈ L.arc := ⟨s, ⟨lt_of_le_of_ne hs.1 hs0.symm, lt_of_le_of_ne hs.2 hs1⟩, he⟩
  exact hi ((S.real τ hτ).mp harc)

theorem half_regions_nonempty :
    (S.V ∩ {τ : ℂ | 0 < τ.im}).Nonempty ∧ (S.V ∩ {τ : ℂ | τ.im < 0}).Nonempty := by
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp S.isOpen _ S.center
  have hp : (t : ℂ) + ((ε/2 : ℝ) : ℂ)*I ∈ ball (t : ℂ) ε := by
    rw [mem_ball, dist_eq_norm]
    have hh : (t : ℂ) + ((ε/2 : ℝ) : ℂ)*I - (t : ℂ) = ((ε/2 : ℝ) : ℂ)*I := by ring
    rw [hh, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hm : (t : ℂ) - ((ε/2 : ℝ) : ℂ)*I ∈ ball (t : ℂ) ε := by
    rw [mem_ball, dist_eq_norm]
    have hh : (t : ℂ) - ((ε/2 : ℝ) : ℂ)*I - (t : ℂ) = -(((ε/2 : ℝ) : ℂ)*I) := by ring
    rw [hh, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  constructor
  · exact ⟨_, he hp, by simpa using half_pos hε⟩
  · exact ⟨_, he hm, by simpa using neg_neg_of_pos (half_pos hε)⟩

/-- Analytic continuation preserves the exponential identity throughout a shore chart. -/
theorem exp_identity_of_region {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E (L.γ '' S.V)) {P : Set ℂ} (hP : IsOpen P)
    (hPi : ∀ τ ∈ P, τ.im ≠ 0) (hVP : (S.V ∩ P).Nonempty)
    (hagree : ∀ τ ∈ S.V, τ ∈ P → arcLog L (L.γ τ) = E (L.γ τ)) :
    ∀ τ ∈ S.V, Complex.exp (E (L.γ τ)) * (L.γ 0 - L.γ τ) = L.γ 1 - L.γ τ := by
  have hg : AnalyticOnNhd ℂ L.γ S.V := L.analyticOnNhd.mono S.subset
  have he : AnalyticOnNhd ℂ (fun τ => E (L.γ τ)) S.V :=
    (hE.analyticOnNhd S.image_open).comp hg (fun τ hτ => ⟨τ, hτ, rfl⟩)
  have hf : AnalyticOnNhd ℂ (fun τ => Complex.exp (E (L.γ τ)) * (L.γ 0 - L.γ τ)) S.V :=
    he.cexp.mul (analyticOnNhd_const.sub hg)
  have hk : AnalyticOnNhd ℂ (fun τ => L.γ 1 - L.γ τ) S.V := analyticOnNhd_const.sub hg
  obtain ⟨τ0, hτ0, hτ0P⟩ := hVP
  apply hf.eqOn_of_preconnected_of_eventuallyEq hk S.connected hτ0
  filter_upwards [S.isOpen.mem_nhds hτ0, hP.mem_nhds hτ0P] with τ hτ hτP
  have hz := S.off_range hτ (hPi τ hτP)
  rw [← hagree τ hτ hτP, exp_arcLog L hz]
  apply div_mul_cancel₀
  exact sub_ne_zero.mpr (S.ends τ hτ).1.symm

theorem exp_plus : ∀ τ ∈ S.V,
    Complex.exp (S.Ep (L.γ τ)) = (L.γ 1 - L.γ τ) / (L.γ 0 - L.γ τ) := by
  have he := S.exp_identity_of_region S.Ep_hol
    (isOpen_lt continuous_const Complex.continuous_im)
    (fun τ hτ => ne_of_gt hτ) S.half_regions_nonempty.1 S.plus
  intro τ hτ
  exact (eq_div_iff (sub_ne_zero.mpr (S.ends τ hτ).1.symm)).mpr (he τ hτ)

theorem exp_minus : ∀ τ ∈ S.V,
    Complex.exp (S.Em (L.γ τ)) = (L.γ 1 - L.γ τ) / (L.γ 0 - L.γ τ) := by
  have he := S.exp_identity_of_region S.Em_hol
    (isOpen_lt Complex.continuous_im continuous_const)
    (fun τ hτ => ne_of_lt hτ) S.half_regions_nonempty.2 S.minus
  intro τ hτ
  exact (eq_div_iff (sub_ne_zero.mpr (S.ends τ hτ).1.symm)).mpr (he τ hτ)

end ShoreWindow
end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.exp_plus
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ShoreWindow.exp_minus
