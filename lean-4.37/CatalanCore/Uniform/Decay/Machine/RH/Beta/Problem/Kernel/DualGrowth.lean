module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.DualDensity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Matrix Set Filter Topology Bornology

noncomputable def topBranchLimit {n : ℕ} (x : Fin n → ℂ) : ℂ :=
  ∑ r : Fin n, x r * (if r.val = n-1 then (2 : ℂ)^r.val else 0)
noncomputable def massPairing {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) : ℂ :=
  ∑ r : Fin p.n, x r * ∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s

theorem tendsto_affine_ratio (ξ : ℂ) : Tendsto (fun z : ℂ => (z-ξ)/z)
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (1 : ℂ)) := by
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1 : ℂ))
    (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (1 : ℂ))).sub ((tendsto_inv₀_cobounded.mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).const_mul ξ)
  simp only [mul_zero, sub_zero] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  field_simp
  <;> ring

theorem affine_first_limit {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℂ) (ξ : ℂ) :
    Tendsto (fun z : ℂ => (z-ξ)*(branchPolynomial x).eval (z₂ z)/z^n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (topBranchLimit x)) := by
  have hpower (r : Fin n) : Tendsto (fun z : ℂ => z₂ z^r.val / z^(n-1))
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (if r.val = n-1 then (2 : ℂ)^r.val else 0)) := by
    by_cases hr : r.val < n-1
    · simpa only [if_neg (show r.val ≠ n-1 by omega)] using tendsto_z₂_pow_div_zero hr
    · have he : r.val = n-1 := by have hh := r.isLt; omega
      rw [he, if_pos rfl]
      exact (tendsto_z₂_pow_self_ratio (n-1)).mono_left inf_le_left
  have ht := tendsto_finsetSum Finset.univ (fun (r : Fin n) _ =>
    ((tendsto_affine_ratio ξ).mul (hpower r)).const_mul (x r))
  simp only [one_mul] at ht
  apply ht.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  rw [eval_branchPolynomial, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  have hn' : z^n = z^(n-1)*z := by rw [← pow_succ]; congr 1; omega
  rw [hn']
  field_simp
  <;> ring

theorem affine_second_limit {n : ℕ} (x : Fin n → ℂ) (ξ : ℂ) :
    Tendsto (fun z : ℂ => (z-ξ)*(branchPolynomial x).eval (z₁ z)/z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 ((branchPolynomial x).eval 0)) := by
  have hP := ((branchPolynomial x).continuous.tendsto 0).comp tendsto_z₁_zero
  have ht := (tendsto_affine_ratio ξ).mul hP
  simp only [one_mul] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by change ((z-ξ)/z)*(branchPolynomial x).eval (z₁ z) = _; ring)

theorem dualRow_third_limit {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) (ξ C : ℂ) :
    Tendsto (fun z : ℂ => dualRow t k x ξ C z 2)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (C-massPairing t k x)) := by
  have hR (r : Fin p.n) := (tendsto_mul_rowCauchy hp t k ((r : ℤ)-p.g) (by omega)
      (by have hr := r.isLt; omega)).sub
    ((tendsto_rowCauchy_zero hp t k ((r : ℤ)-p.g) (by omega) (by have hr := r.isLt; omega)).const_mul ξ)
  have ht := (tendsto_finsetSum Finset.univ (fun (r : Fin p.n) _ => (hR r).const_mul (x r))).add_const C
  have he : (∑ r : Fin p.n, x r * (-(∫ s : ℝ, rowMass p t k ((r : ℤ)-p.g) s) - ξ*0)) + C = C-massPairing t k x := by
    simp only [mul_zero, sub_zero, mul_neg, Finset.sum_neg_distrib, massPairing]
    ring
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    change (∑ r : Fin p.n, x r * (z * rowCauchy p t k ((r : ℤ)-p.g) z - ξ * rowCauchy p t k ((r : ℤ)-p.g) z)) + C = dualRow t k x ξ C z 2
    rw [dualRow_third]
    unfold polynomialCauchy
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    ring)

#print axioms affine_first_limit
#print axioms dualRow_third_limit
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel


