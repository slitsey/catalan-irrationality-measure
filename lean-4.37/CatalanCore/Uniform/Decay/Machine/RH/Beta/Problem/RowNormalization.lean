module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialPairing
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PolynomialRow

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set MeasureTheory Bornology Matrix

theorem tendsto_z₂_pow_div_zero {r n : ℕ} (hr : r < n) :
    Tendsto (fun z : ℂ => z₂ z ^ r / z ^ n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hi : Tendsto (fun z : ℂ => z⁻¹ ^ (n - r)) (cobounded ℂ) (𝓝 ((0 : ℂ) ^ (n - r))) :=
    tendsto_inv₀_cobounded.pow (n - r)
  have hi0 : Tendsto (fun z : ℂ => z⁻¹ ^ (n - r)) (cobounded ℂ) (𝓝 0) := by
    simpa only [zero_pow (show n - r ≠ 0 by omega)] using hi
  have ht := (tendsto_z₂_ratio.pow r).mul hi0
  simp only [mul_zero] at ht
  apply (ht.mono_left (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)).congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  have hz0 : z ≠ 0 := by intro h; apply hz; simp [h]
  change (z₂ z / z) ^ r * z⁻¹ ^ (n - r) = z₂ z ^ r / z ^ n
  rw [div_pow, inv_pow, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add, Nat.add_sub_of_le hr.le]
  rfl

theorem tendsto_branchPolynomial_z₂_scaled_zero {n : ℕ} (x : Fin n → ℂ) :
    Tendsto (fun z : ℂ => (branchPolynomial x).eval (z₂ z) / z ^ n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun (r : Fin n) _ =>
    (tendsto_z₂_pow_div_zero r.isLt).const_mul (x r))
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun z => by
    change (∑ r : Fin n, x r * (z₂ z ^ (r : ℕ) / z ^ n)) = (branchPolynomial x).eval (z₂ z) / z ^ n
    rw [eval_branchPolynomial, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring)

theorem tendsto_branchPolynomial_z₁_scaled_zero {n : ℕ} (x : Fin n → ℂ) :
    Tendsto (fun z : ℂ => (branchPolynomial x).eval (z₁ z) / z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have ht := ((branchPolynomial x).continuous.tendsto 0).comp tendsto_z₁_zero
  have hh := ht.mul (tendsto_inv₀_cobounded.mono_left inf_le_left)
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using hh

theorem tendsto_polynomialLast_scaled_zero {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) (hx : x ᵥ* A p t k = 0) :
    Tendsto (fun z : ℂ => polynomialLast t k x z * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  have hm : ∀ c < p.n, (∫ s in Icc (0 : ℝ) 1,
      polynomialColumnDensity t k x s * (s : ℂ) ^ c) = 0 := by
    intro c hc
    rw [polynomialColumnDensity_moment hp t k x]
    exact congrFun hx ⟨c, hc⟩
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_polynomialColumnDensity hp t k x) hsource (p.n - 1)
    (fun c hc => hm c (by omega))
  have hn : p.n - 1 + 1 = p.n := by have hh := hp.1; omega
  rw [hn, hm (p.n - 1) (by have hh := hp.1; omega), neg_zero] at ht
  have hscaled := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  simp only [mul_zero] at hscaled
  apply hscaled.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ p.n *
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (polynomialColumnDensity t k x) z) =
    polynomialLast t k x z * z ^ p.n
  rw [cauchyAlong_polynomialColumnDensity hp t k x hz]
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

theorem polynomialRow_infty {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ)
    (hx : x ᵥ* A p t k = 0) :
    Tendsto (fun z => ![polynomialRow t k x z 0 / z ^ p.n, polynomialRow t k x z 1 / z,
      polynomialRow t k x z 2, polynomialRow t k x z 3 * z ^ p.n])
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_branchPolynomial_z₂_scaled_zero x
  · exact tendsto_branchPolynomial_z₁_scaled_zero x
  · exact tendsto_polynomialCauchy_zero hp t k x
  · exact tendsto_polynomialLast_scaled_zero hp t k x hx

#print axioms polynomialRow_infty

end CatalanCore.Uniform.Decay.Machine.RH.Beta
