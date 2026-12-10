module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.InfinityPolynomial

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

noncomputable def numeratorRatio (d : Data) (u : ℂ) : ℂ := CoverAux.eval d.N (d.z u)/d.piValue u
noncomputable def radicalRatio (d : Data) (u : ℂ) : ℂ := -d.y u/d.piValue u
noncomputable def discriminantInfinity (d : Data) (n q : ℕ) (u : ℂ) : ℂ :=
  polynomialInfinity d (discriminantPolynomial d) (2*(n-q)) u / polynomialInfinity d d.E (2*n) u
noncomputable def numeratorSquareInfinity (d : Data) (n : ℕ) (u : ℂ) : ℂ :=
  (polynomialInfinity d d.N n u)^2 / polynomialInfinity d d.E (2*n) u

theorem numeratorRatio_differentiable (d : Data) (hη : 0 < d.η) : DifferentiableOn ℂ (numeratorRatio d) upper := by
  intro u hu
  have hN : DifferentiableAt ℂ (fun v => CoverAux.eval d.N (d.z v)) u :=
    (Polynomial.differentiable (d.N.map (algebraMap ℝ ℂ))).differentiableAt.comp u
      (differentiableAt_projection d.ξ d.η hu)
  exact (hN.div (d.piValue_differentiable hη hu) (d.piValue_ne_zero hη hu)).differentiableWithinAt

theorem radicalRatio_differentiable (d : Data) (hη : 0 < d.η) : DifferentiableOn ℂ (radicalRatio d) upper := by
  intro u hu
  exact ((d.y_differentiable hη hu).neg.div (d.piValue_differentiable hη hu)
    (d.piValue_ne_zero hη hu)).differentiableWithinAt

theorem numeratorSquareInfinity_analytic (d : Data) (hη : 0 < d.η) {n q : ℕ} (hm : InfinityMatching d n q) :
    AnalyticAt ℂ (numeratorSquareInfinity d n) 0 :=
  ((polynomialInfinity_analytic d hη d.N n).pow 2).div (polynomialInfinity_analytic d hη d.E (2*n))
    (polynomialInfinity_zero_ne d hη d.E (2*n) hm.E_top)

theorem discriminantInfinity_analytic (d : Data) (hη : 0 < d.η) {n q : ℕ} (hm : InfinityMatching d n q) :
    AnalyticAt ℂ (discriminantInfinity d n q) 0 :=
  (polynomialInfinity_analytic d hη _ _).div (polynomialInfinity_analytic d hη d.E (2*n))
    (polynomialInfinity_zero_ne d hη d.E (2*n) hm.E_top)

theorem numeratorSquareInfinity_zero_ne (d : Data) (hη : 0 < d.η) {n q : ℕ} (hm : InfinityMatching d n q) :
    numeratorSquareInfinity d n 0 ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 (polynomialInfinity_zero_ne d hη d.N n hm.N_top))
    (polynomialInfinity_zero_ne d hη d.E (2*n) hm.E_top)

theorem discriminantInfinity_zero_ne (d : Data) (hη : 0 < d.η) {n q : ℕ} (hm : InfinityMatching d n q) :
    discriminantInfinity d n q 0 ≠ 0 :=
  div_ne_zero (polynomialInfinity_zero_ne d hη _ _ hm.D_top)
    (polynomialInfinity_zero_ne d hη d.E (2*n) hm.E_top)

theorem numeratorRatio_square (d : Data) (h : d.Admissible) {n q : ℕ} (hm : InfinityMatching d n q)
    {u : ℂ} (hu : u ∈ upper) : numeratorRatio d u^2 = numeratorSquareInfinity d n u := by
  have hu0 := upper_ne_zero hu
  have hE0 : CoverAux.eval d.E (d.z u) ≠ 0 := by
    rw [← d.piValue_sq]
    exact pow_ne_zero 2 (d.piValue_ne_zero h.η_pos hu)
  have hpow : (u^n)^2 = u^(2*n) := by rw [← pow_mul,Nat.mul_comm]
  rw [numeratorRatio,numeratorSquareInfinity,div_pow,d.piValue_sq,
    polynomialInfinity_eq d h.η_pos _ _ hm.N_degree hu,
    polynomialInfinity_eq d h.η_pos _ _ hm.E_degree hu,Data.z_deck,mul_pow,hpow]
  field_simp [hu0,hE0]

theorem radicalRatio_square (d : Data) (h : d.Admissible) {n q : ℕ} (hm : InfinityMatching d n q)
    {u : ℂ} (hu : u ∈ upper) : radicalRatio d u^2 = (u^q)^2*discriminantInfinity d n q u := by
  have hu0 := upper_ne_zero hu
  have hE0 : CoverAux.eval d.E (d.z u) ≠ 0 := by
    rw [← d.piValue_sq]
    exact pow_ne_zero 2 (d.piValue_ne_zero h.η_pos hu)
  have hpow : (u^q)^2*u^(2*(n-q)) = u^(2*n) := by
    rw [← pow_mul,← pow_add]
    congr 1
    have := hm.q_le
    omega
  rw [radicalRatio,div_pow,neg_sq,d.y_sq h hu,d.piValue_sq,discriminantInfinity,
    polynomialInfinity_eq d h.η_pos _ _ hm.D_degree hu,
    polynomialInfinity_eq d h.η_pos _ _ hm.E_degree hu,Data.z_deck]
  simp only [discriminantPolynomial,CoverAux.eval_sub,CoverAux.eval_pow]
  have heq : (u^q)^2*(u^(2*(n-q))*(CoverAux.eval d.N (d.z u)^2-CoverAux.eval d.E (d.z u))/
      (u^(2*n)*CoverAux.eval d.E (d.z u))) =
      ((u^q)^2*u^(2*(n-q)))*(CoverAux.eval d.N (d.z u)^2-CoverAux.eval d.E (d.z u))/
      (u^(2*n)*CoverAux.eval d.E (d.z u)) := by ring
  rw [heq,hpow]
  field_simp [hu0,hE0]

theorem infinity_ratio_extensions (d : Data) (h : d.Admissible) {n q : ℕ} (hm : InfinityMatching d n q) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧ AnalyticAt ℂ B 0 ∧ B 0 ≠ 0 ∧
      numeratorRatio d =ᶠ[𝓝[upper] (0 : ℂ)] A ∧
      radicalRatio d =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => u^q*B u) := by
  obtain ⟨A,hA,hA0,hAe⟩ := upper_even_square_extension 0 (numeratorRatio_differentiable d h.η_pos)
    (numeratorSquareInfinity_analytic d h.η_pos hm) (numeratorSquareInfinity_zero_ne d h.η_pos hm) (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simpa only [pow_zero,one_pow,one_mul] using numeratorRatio_square d h hm hu)
  obtain ⟨B,hB,hB0,hBe⟩ := upper_even_square_extension q (radicalRatio_differentiable d h.η_pos)
    (discriminantInfinity_analytic d h.η_pos hm) (discriminantInfinity_zero_ne d h.η_pos hm) (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact radicalRatio_square d h hm hu)
  refine ⟨A,B,hA,hA0,hB,hB0,?_,hBe⟩
  filter_upwards [hAe] with u hu
  simpa only [pow_zero,one_mul] using hu

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
