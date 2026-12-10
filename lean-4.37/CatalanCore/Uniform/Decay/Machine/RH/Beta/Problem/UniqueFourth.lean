module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueThird
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialLast
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ReverseMoments

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology Set Bornology

theorem IsRow.fourth_pole_vanish {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * v z 3)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rcases hc with rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := hv.neg_one
    apply pole_vanish_of_norm_bound (C := C)
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    filter_upwards [hC] with z hz
    exact fun hi => (hz hi).2.2.2
  · obtain ⟨C, hC⟩ := hv.zero
    apply pole_vanish_of_norm_bound (C := C)
    simp only [Complex.ofReal_zero]
    filter_upwards [hC] with z hz
    exact fun hi => (norm_le_pi_norm (v z) 3).trans (hz hi)
  · obtain ⟨C, hC⟩ := hv.one
    apply pole_vanish_of_norm_bound (C := C)
    simp only [Complex.ofReal_one]
    filter_upwards [hC] with z hz
    exact fun hi => (norm_le_pi_norm (v z) 3).trans (hz hi)

theorem IsRow.fourth_eq_polynomialLast {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hp : p.Adm) (x : Fin p.n → ℂ)
    (hthird : ∀ z : ℂ, z.im ≠ 0 → v z 2 = polynomialCauchy t k x z) :
    ∀ z : ℂ, z.im ≠ 0 → v z 3 = polynomialLast t k x z := by
  have hf : DifferentiableOn ℂ (fun z => v z 3 - polynomialLast t k x z) {z | z.im ≠ 0} :=
    ((differentiableOn_pi.mp hv.holo) 3).sub (polynomialLast_holo hp t k x)
  have hboundary : ∀ a : ℝ, a ≠ -1 → a ≠ 0 → a ≠ 1 →
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧ ∀ᶠ z in 𝓝 (a : ℂ),
        z.im ≠ 0 → v z 3 - polynomialLast t k x z = F z := by
    intro a hn h0 h1
    obtain ⟨G, hG, hrelG⟩ := hv.jump a hn h0 h1
    obtain ⟨H, hH, hrelH⟩ := polynomialLast_jump hp t k x h0 h1
    refine ⟨fun z => G z 3 - H z, ((analyticAt_pi_iff.mp hG) 3).sub hH, ?_⟩
    filter_upwards [hrelG, hrelH] with z hzG hzH
    intro hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hh := congrFun (hzG.2 hi) 3
      rw [jump_fourth, hthird z (ne_of_lt hi)] at hh
      have hlast := hzH.2 hi
      split_ifs at hh hlast <;> linear_combination hh - hlast
    · rw [hzG.1 hi, hzH.1 hi]
  have hpole : ∀ c : ℝ, c = -1 ∨ c = 0 ∨ c = 1 → Tendsto
      (fun z : ℂ => (z - (c : ℂ)) * (v z 3 - polynomialLast t k x z))
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    intro c hc
    have ht := (hv.fourth_pole_vanish hc).sub (polynomialLast_endpoint_pole_vanish hp t k x hc)
    simp only [sub_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun z => by ring)
  have hlast : Tendsto (fun z => v z 3 * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp hv.infty) (3 : Fin 4)
  have hlast0 : Tendsto (fun z => v z 3)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    simpa only [pow_zero, mul_one] using tendsto_lower_power_mul_zero (Nat.zero_le p.n) hlast
  have hinfty := hlast0.sub ((tendsto_polynomialLast_zero hp t k x).mono_left inf_le_left)
  simp only [sub_zero] at hinfty
  intro z hz
  exact sub_eq_zero.mp (offReal_eq_zero_of_germs hf hboundary hpole hinfty z hz)

#print axioms IsRow.fourth_eq_polynomialLast

end CatalanCore.Uniform.Decay.Machine.RH.Beta
