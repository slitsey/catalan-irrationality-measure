module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueGrowth
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ChebyshevDifference
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.BranchInfinity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Bornology Asymptotics Polynomial

theorem IsRow.tendsto_second_div_sq_zero {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) : Tendsto (fun z => v z 1 / sq z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hs : Tendsto (fun z : ℂ => z / sq z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 1) := by
    have ht := (tendsto_sq_ratio.inv₀ (by norm_num)).mono_left
      (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
    simpa only [Pi.inv_apply, inv_div, inv_one] using ht
  have ht := hv.tendsto_second_zero.mul hs
  simp only [zero_mul] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  field_simp [hz0, sq_ne_zero_offReal hz]

theorem tendsto_polynomial_z₁_div_sq_zero (Q : Polynomial ℂ) :
    Tendsto (fun z : ℂ => Q.eval (z₁ z) / sq z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := ((Q.continuous.tendsto 0).comp tendsto_z₁_zero).mul tendsto_inv_sq_zero
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using ht

theorem IsRow.first_columns_polynomial {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hn : 1 ≤ p.n) :
    ∃ x : Fin p.n → ℂ, ∀ z : ℂ, z.im ≠ 0 →
      v z 0 = (branchPolynomial x).eval (z₂ z) ∧ v z 1 = (branchPolynomial x).eval (z₁ z) := by
  obtain ⟨P, hPdeg, hP⟩ := hv.first_sum_polynomial hn
  obtain ⟨x, hx⟩ := exists_branch_sum_of_polynomial hPdeg
  let E : ℂ → ℂ := extendFrom {z : ℂ | z.im ≠ 0} (fun z => (v z 0 - v z 1) / sq z)
  let D : ℂ → ℂ := fun z => E z - (differencePolynomial x).eval z
  have hD : Differentiable ℂ D :=
    hv.first_difference_extension_differentiable.sub (differencePolynomial x).differentiable
  have hsum (z : ℂ) (hz : z.im ≠ 0) :
      v z 0 + v z 1 = (branchPolynomial x).eval (z₂ z) + (branchPolynomial x).eval (z₁ z) :=
    (hP z hz).symm.trans (hx z)
  have hzero : Tendsto D (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    have ht := (hv.tendsto_second_div_sq_zero.const_mul (-2 : ℂ)).add
      ((tendsto_polynomial_z₁_div_sq_zero (branchPolynomial x)).const_mul (2 : ℂ))
    simp only [mul_zero, add_zero] at ht
    apply ht.congr'
    have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
      simp only [eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    filter_upwards [him] with z hz
    have hd : (differencePolynomial x).eval z =
        ((branchPolynomial x).eval (z₂ z) - (branchPolynomial x).eval (z₁ z)) / sq z := by
      apply (eq_div_iff (sq_ne_zero_offReal hz)).mpr
      linear_combination -(branchPolynomial_difference x z)
    dsimp only [D, E]
    rw [extendFrom_offReal_eq hv.first_difference_holo hz, hd]
    field_simp [sq_ne_zero_offReal hz]
    linear_combination -(hsum z hz)
  have hsmall : D =o[cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}] (fun _ : ℂ => (1 : ℂ)) :=
    (isLittleO_one_iff ℂ).mpr hzero
  have hsmall' := isLittleO_cobounded_of_offReal hD.continuous continuous_const hsmall
  have hzero' : Tendsto D (cocompact ℂ) (𝓝 0) := by
    simpa only [Metric.cobounded_eq_cocompact] using (isLittleO_one_iff ℂ).mp hsmall'
  refine ⟨x, ?_⟩
  intro z hz
  have hd0 := hD.apply_eq_of_tendsto_cocompact z hzero'
  change E z - (differencePolynomial x).eval z = 0 at hd0
  rw [show E z = (v z 0 - v z 1) / sq z from extendFrom_offReal_eq hv.first_difference_holo hz] at hd0
  field_simp [sq_ne_zero_offReal hz] at hd0
  have hdiff : v z 0 - v z 1 =
      (branchPolynomial x).eval (z₂ z) - (branchPolynomial x).eval (z₁ z) := by
    linear_combination hd0 - branchPolynomial_difference x z
  constructor
  · linear_combination (hsum z hz + hdiff) / 2
  · linear_combination (hsum z hz - hdiff) / 2

#print axioms IsRow.first_columns_polynomial

end CatalanCore.Uniform.Decay.Machine.RH.Beta
