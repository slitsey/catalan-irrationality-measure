module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PowerNormalization

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set MeasureTheory Bornology Matrix

noncomputable def fullDensity (p : Tuple) (t k u v w : ℂ) (x : Fin p.n → ℂ) (s : ℝ) : ℂ :=
  u * columnDensity p t k ((p.n : ℤ) - p.g) s + v * columnDensity p t k (-1 - p.g) s +
    w * constantDensity p s + polynomialColumnDensity t k x s

theorem integrable_fullDensity {p : Tuple} (hp : p.Adm) (t k u v w : ℂ) (x : Fin p.n → ℂ) :
    Integrable (fullDensity p t k u v w x) (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((((integrable_columnDensity hp t k ((p.n : ℤ) - p.g) (by have hn := hp.1; omega) le_rfl).const_mul u).add
    ((integrable_columnDensity hp t k (-1 - p.g) (by omega) (by have hn := hp.1; omega)).const_mul v)).add
    ((integrable_constantDensity p).const_mul w)).add (integrable_polynomialColumnDensity hp t k x)

theorem fullRow_last_cauchy {p : Tuple} (hp : p.Adm) (t k u v w : ℂ) (x : Fin p.n → ℂ)
    {z : ℂ} (hz : z.im ≠ 0) :
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (fullDensity p t k u v w x) z =
      (2 * Real.pi * Complex.I) * fullRow p t k u v w x z 3 := by
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |z.im| ≤ ‖(s : ℂ) - z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((s : ℂ) - z)
  have hI (f : ℝ → ℂ) (hf : Integrable f (volume.restrict (Icc (0 : ℝ) 1))) :=
    integrable_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable hf (abs_pos.mpr hz) hsep
  have h1 := (hI _ (integrable_columnDensity hp t k ((p.n : ℤ) - p.g) (by have hn := hp.1; omega) le_rfl)).const_mul u
  have h2 := (hI _ (integrable_columnDensity hp t k (-1 - p.g) (by omega) (by have hn := hp.1; omega))).const_mul v
  have h3 := (hI _ (integrable_constantDensity p)).const_mul w
  have h4 := hI _ (integrable_polynomialColumnDensity hp t k x)
  have hi12 := integral_add h1 h2
  have hi123 := integral_add (h1.add h2) h3
  have hi1234 := integral_add ((h1.add h2).add h3) h4
  simp only [Pi.add_apply] at hi12 hi123 hi1234
  have heq : cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (fullDensity p t k u v w x) z =
      u * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (columnDensity p t k ((p.n : ℤ) - p.g)) z +
      v * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (columnDensity p t k (-1 - p.g)) z +
      w * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (constantDensity p) z +
      cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (polynomialColumnDensity t k x) z := by
    unfold cauchyAlong fullDensity
    simp only [add_mul, mul_assoc]
    rw [hi1234, hi123, hi12]
    simp only [integral_const_mul]
  rw [heq, cauchyAlong_polynomialColumnDensity hp t k x hz]
  change _ = (2 * Real.pi * Complex.I) *
    (u * columnCauchy p t k ((p.n : ℤ) - p.g) z + v * columnCauchy p t k (-1 - p.g) z +
      w * constantColumn p z + polynomialLast t k x z)
  unfold columnCauchy constantColumn
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp
  <;> ring

theorem columnDensity_moment {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    (∫ s in Icc (0 : ℝ) 1, columnDensity p t k e s * (s : ℂ) ^ c) = moment p t k e c := by
  convert rowCauchy_moment hp t k e he he' c using 1
  congr 1
  funext s
  unfold columnDensity
  push_cast
  rw [pow_add]
  ring

noncomputable def constantMoment (p : Tuple) (c : ℕ) : ℂ :=
  ∫ s in Icc (0 : ℝ) 1, constantDensity p s * (s : ℂ) ^ c

theorem fullDensity_moment {p : Tuple} (hp : p.Adm) (t k u v w : ℂ) (x : Fin p.n → ℂ) (c : ℕ) :
    (∫ s in Icc (0 : ℝ) 1, fullDensity p t k u v w x s * (s : ℂ) ^ c) =
      u * moment p t k ((p.n : ℤ) - p.g) c + v * moment p t k (-1 - p.g) c +
      w * constantMoment p c + ∑ r : Fin p.n, x r * entry p t k r c := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hI (f : ℝ → ℂ) (hf : Integrable f (volume.restrict (Icc (0 : ℝ) 1))) :=
    integrable_mul_pow_bounded_source Complex.continuous_ofReal.aestronglyMeasurable hf hsource c
  have h1 := (hI _ (integrable_columnDensity hp t k ((p.n : ℤ) - p.g) (by have hn := hp.1; omega) le_rfl)).const_mul u
  have h2 := (hI _ (integrable_columnDensity hp t k (-1 - p.g) (by omega) (by have hn := hp.1; omega))).const_mul v
  have h3 := (hI _ (integrable_constantDensity p)).const_mul w
  have h4 := hI _ (integrable_polynomialColumnDensity hp t k x)
  have hi12 := integral_add h1 h2
  have hi123 := integral_add (h1.add h2) h3
  have hi1234 := integral_add ((h1.add h2).add h3) h4
  simp only [Pi.add_apply] at hi12 hi123 hi1234
  unfold fullDensity
  simp only [add_mul, mul_assoc]
  rw [hi1234, hi123, hi12]
  simp only [integral_const_mul]
  rw [columnDensity_moment hp t k _ (by have hn := hp.1; omega) le_rfl,
    columnDensity_moment hp t k _ (by omega) (by have hn := hp.1; omega),
    polynomialColumnDensity_moment hp t k x]
  rfl

theorem fullRow_last_limit {p : Tuple} (hp : p.Adm) (t k u v w d : ℂ) (x : Fin p.n → ℂ)
    (hm : ∀ c < p.n - 1, (∫ s in Icc (0 : ℝ) 1, fullDensity p t k u v w x s * (s : ℂ) ^ c) = 0)
    (hl : (∫ s in Icc (0 : ℝ) 1, fullDensity p t k u v w x s * (s : ℂ) ^ (p.n - 1)) =
      -(2 * Real.pi * Complex.I) * d) :
    Tendsto (fun z => fullRow p t k u v w x z 3 * z ^ p.n)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 d) := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have ht := tendsto_pow_mul_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_fullDensity hp t k u v w x) hsource (p.n - 1) hm
  have hn : p.n - 1 + 1 = p.n := by have hh := hp.1; omega
  rw [hn, hl] at ht
  have hscaled := (ht.const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).mono_left
    (inf_le_left : cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0} ≤ cobounded ℂ)
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hval : (2 * Real.pi * Complex.I : ℂ)⁻¹ * (-(-(2 * Real.pi * Complex.I) * d)) = d := by field_simp
  rw [hval] at hscaled
  apply hscaled.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ p.n *
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (fullDensity p t k u v w x) z) =
    fullRow p t k u v w x z 3 * z ^ p.n
  rw [fullRow_last_cauchy hp t k u v w x hz]
  field_simp

#print axioms fullRow_last_limit
#print axioms fullDensity_moment

end CatalanCore.Uniform.Decay.Machine.RH.Beta
