module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.UniqueFourth
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PairingIdentity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set MeasureTheory Bornology Matrix

noncomputable def polynomialColumnDensity {p : Tuple} (t k : ℂ) (x : Fin p.n → ℂ) (s : ℝ) : ℂ :=
  ∑ r : Fin p.n, x r * columnDensity p t k ((r : ℤ) - p.g) s

theorem integrable_polynomialColumnDensity {p : Tuple} (hp : p.Adm) (t k : ℂ) (x : Fin p.n → ℂ) :
    Integrable (polynomialColumnDensity t k x) (volume.restrict (Icc (0 : ℝ) 1)) := by
  change Integrable (fun s => ∑ r : Fin p.n, x r * columnDensity p t k ((r : ℤ) - p.g) s) _
  apply integrable_finsetSum Finset.univ
  intro r _
  exact (integrable_columnDensity hp t k ((r : ℤ) - p.g) (by omega)
    (by have hr := r.isLt; omega)).const_mul (x r)

theorem cauchyAlong_polynomialColumnDensity {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal
      (polynomialColumnDensity t k x) z = (2 * Real.pi * Complex.I) * polynomialLast t k x z := by
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ) - z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((s : ℂ) - z)
  have hI (r : Fin p.n) : Integrable (fun s : ℝ =>
      x r * (columnDensity p t k ((r : ℤ) - p.g) s * ((s : ℂ) - z)⁻¹))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
      (integrable_columnDensity hp t k _ (by omega) (by have hr := r.isLt; omega))
      (abs_pos.mpr hz) hsep).const_mul (x r)
  unfold cauchyAlong polynomialColumnDensity
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun r _ => hI r)]
  simp only [integral_const_mul, polynomialLast, Finset.mul_sum, columnCauchy, cauchyAlong]
  apply Finset.sum_congr rfl
  intro r _
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp

theorem polynomialColumnDensity_moment {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (x : Fin p.n → ℂ) (c : ℕ) :
    (∫ s in Icc (0 : ℝ) 1, polynomialColumnDensity t k x s * (s : ℂ) ^ c) =
      ∑ r : Fin p.n, x r * entry p t k r c := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hI (r : Fin p.n) := (integrable_mul_pow_bounded_source
    Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_columnDensity hp t k ((r : ℤ) - p.g) (by omega)
      (by have hr := r.isLt; omega)) hsource c).const_mul (x r)
  unfold polynomialColumnDensity
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ (fun r _ => hI r)]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [entry_eq_moment]
  congr 1
  convert rowCauchy_moment hp t k ((r : ℤ) - p.g) (by omega)
    (by have hr := r.isLt; omega) c using 1
  congr 1
  funext s
  unfold columnDensity
  push_cast
  rw [pow_add]
  ring

theorem IsRow.polynomial_pairing_zero {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsRow p t k 0 v) (hp : p.Adm) (x : Fin p.n → ℂ)
    (hlast : ∀ z : ℂ, z.im ≠ 0 → v z 3 = polynomialLast t k x z) :
    x ᵥ* A p t k = 0 := by
  have hdecay : Tendsto (fun z => cauchyAlong (volume.restrict (Icc (0 : ℝ) 1))
      Complex.ofReal (polynomialColumnDensity t k x) z * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
    have hvlast : Tendsto (fun z => v z 3 * z ^ p.n)
        (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
      simpa using (tendsto_pi_nhds.mp hv.infty) (3 : Fin 4)
    have ht := hvlast.const_mul (2 * Real.pi * Complex.I : ℂ)
    simp only [mul_zero] at ht
    apply ht.congr'
    have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
      simp only [eventually_inf_principal]
      exact Eventually.of_forall (fun z hz => hz)
    filter_upwards [him] with z hi
    change (2 * Real.pi * Complex.I : ℂ) * (v z 3 * z ^ p.n) =
      cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal
        (polynomialColumnDensity t k x) z * z ^ p.n
    rw [cauchyAlong_polynomialColumnDensity hp t k x hi, hlast z hi]
    ring
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hm := cauchyAlong_moments_zero_of_decay Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_polynomialColumnDensity hp t k x) hsource hdecay
  funext c
  have hh := hm c c.isLt
  rw [polynomialColumnDensity_moment hp t k x] at hh
  exact hh

#print axioms IsRow.polynomial_pairing_zero

end CatalanCore.Uniform.Decay.Machine.RH.Beta
