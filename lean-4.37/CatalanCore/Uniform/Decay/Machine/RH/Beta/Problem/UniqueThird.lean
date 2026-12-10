module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueFirst
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ScalarUniqueness

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Matrix Filter Topology Set Bornology

theorem jump_third_sub (p : Tuple) (t k : ℂ) (a : ℝ) (z : ℂ) (v w : Fin 4 → ℂ)
    (h0 : v 0 = w 0) (h1 : v 1 = w 1) :
    (v ᵥ* jump p t k a z) 2 - (w ᵥ* jump p t k a z) 2 = v 2 - w 2 := by
  simp only [jump_third]
  rw [h0, h1]
  ring

theorem IsRow.third_pole_vanish {p : Tuple} {t k : ℂ} {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k a v) {c : ℝ} (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * v z 2)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  rcases hc with rfl | rfl | rfl
  · obtain ⟨C, hC⟩ := hv.neg_one
    apply pole_vanish_of_half_bound (C := C)
    simp only [Complex.ofReal_neg, Complex.ofReal_one, sub_neg_eq_add]
    filter_upwards [hC] with z hz
    intro hi
    exact (hz hi).2.2.1
  · obtain ⟨C, hC⟩ := hv.zero
    apply pole_vanish_of_norm_bound (C := C)
    simp only [Complex.ofReal_zero]
    filter_upwards [hC] with z hz
    intro hi
    exact (norm_le_pi_norm (v z) 2).trans (hz hi)
  · obtain ⟨C, hC⟩ := hv.one
    apply pole_vanish_of_norm_bound (C := C)
    simp only [Complex.ofReal_one]
    filter_upwards [hC] with z hz
    intro hi
    exact (norm_le_pi_norm (v z) 2).trans (hz hi)

theorem IsRow.third_difference_germ {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hp : p.Adm) (x : Fin p.n → ℂ)
    (hfirst : ∀ z : ℂ, z.im ≠ 0 →
      v z 0 = (branchPolynomial x).eval (z₂ z) ∧ v z 1 = (branchPolynomial x).eval (z₁ z))
    {a : ℝ} (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (a : ℂ) ∧
      ∀ᶠ z in 𝓝 (a : ℂ), z.im ≠ 0 → v z 2 - polynomialCauchy t k x z = F z := by
  obtain ⟨G, hG, hrelG⟩ := hv.jump a hn h0 h1
  obtain ⟨H, hH, hrelH⟩ := polynomialCauchy_jump hp t k x hn h0 h1
  refine ⟨fun z => G z 2 - H z, ((analyticAt_pi_iff.mp hG) 2).sub hH, ?_⟩
  filter_upwards [hrelG, hrelH] with z hzG hzH
  intro hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hfirstz := hfirst z (ne_of_lt hi)
    have hdiff := jump_third_sub p t k a z (v z) (polynomialRowThree t k x z)
      hfirstz.1 hfirstz.2
    change (v z ᵥ* Beta.jump p t k a z) 2 - (polynomialRowThree t k x z ᵥ* Beta.jump p t k a z) 2 =
      v z 2 - polynomialCauchy t k x z at hdiff
    rw [hzG.2 hi, hzH.2 hi] at hdiff
    exact hdiff.symm
  · rw [hzG.1 hi, hzH.1 hi]

theorem IsRow.third_eq_polynomialCauchy {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hp : p.Adm) (x : Fin p.n → ℂ)
    (hfirst : ∀ z : ℂ, z.im ≠ 0 →
      v z 0 = (branchPolynomial x).eval (z₂ z) ∧ v z 1 = (branchPolynomial x).eval (z₁ z)) :
    ∀ z : ℂ, z.im ≠ 0 → v z 2 = polynomialCauchy t k x z := by
  have hf : DifferentiableOn ℂ (fun z => v z 2 - polynomialCauchy t k x z) {z | z.im ≠ 0} :=
    ((differentiableOn_pi.mp hv.holo) 2).sub (polynomialCauchy_holo hp t k x)
  have hboundary := fun (a : ℝ) (hn : a ≠ -1) (h0 : a ≠ 0) (h1 : a ≠ 1) =>
    hv.third_difference_germ hp x hfirst hn h0 h1
  have hpole : ∀ c : ℝ, c = -1 ∨ c = 0 ∨ c = 1 → Tendsto
      (fun z : ℂ => (z - (c : ℂ)) * (v z 2 - polynomialCauchy t k x z))
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    intro c hc
    have ht := (hv.third_pole_vanish hc).sub (polynomialCauchy_endpoint_pole_vanish hp t k x hc)
    simp only [sub_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall (fun z => by ring)
  have hthird : Tendsto (fun z => v z 2) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp hv.infty) (2 : Fin 4)
  have hinfty := hthird.sub (tendsto_polynomialCauchy_zero hp t k x)
  simp only [sub_zero] at hinfty
  intro z hz
  exact sub_eq_zero.mp (offReal_eq_zero_of_germs hf hboundary hpole hinfty z hz)

#print axioms IsRow.third_eq_polynomialCauchy

end CatalanCore.Uniform.Decay.Machine.RH.Beta
