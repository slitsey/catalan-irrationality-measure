module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Transforms
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyAffine

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter

theorem rowDensity_quadratic_factor {e : ℤ} {C h : ℕ} (hC : 2 ≤ C) (hh : 1 ≤ h)
    {z : ℝ} (hz : z ≠ 0) :
    rowDensity e C h z = (z - 1) ^ 2 * ((1 / 2 : ℝ) * rowDensity (e - 1) (C + 1) (h - 1) z) := by
  have he : z ^ e = z ^ (e - 1) * z := by
    calc
      _ = z ^ ((e - 1) + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ hz, zpow_one]
  have hhp : (1 - tt z) ^ h = (1 - tt z) ^ (h - 1) * (1 - tt z) := by
    rw [← pow_succ]
    congr 1
    omega
  have hCp : tt z ^ (C + 1 - 2) = tt z ^ (C - 2) * tt z := by
    rw [← pow_succ]
    congr 1
    omega
  unfold rowDensity
  rw [he, hhp, hCp, one_sub_tt]
  unfold tt
  field_simp
  <;> ring

noncomputable def quotientMass (p : Tuple) (t k : ℂ) (e : ℤ) (z : ℝ) : ℂ :=
  weight t k z * ((1 / 2 : ℝ) * rowDensity (e - 1) (p.C.toNat + 1) (p.h.toNat - 1) z : ℝ)

theorem integrable_quotientMass {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g + 1) :
    Integrable (quotientMass p t k e) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  have hC0 : 0 ≤ p.C := by omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hf := integrable_rowDensity_of_lower_bound
    (e := e - 1) (C := p.C.toNat + 1) (h := p.h.toNat - 1)
    (by omega) (by omega) (by omega)
  exact integrable_weight_mul (hf.const_mul (1 / 2 : ℝ)).ofReal t k

theorem rowMass_quadratic_factor {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ) :
    ∀ᵐ z : ℝ, rowMass p t k e z = ((z : ℂ) - 1) ^ 2 * quotientMass p t k e z := by
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  have hh : 1 ≤ p.h.toNat := by rcases hp with ⟨_, _, _, _, _, _, _⟩; omega
  filter_upwards [volume.ae_ne (0 : ℝ)] with z hz
  unfold rowMass quotientMass
  rw [rowDensity_quadratic_factor hC hh hz]
  push_cast
  ring

theorem rowDensity_mul_source (e : ℤ) (C h : ℕ) {z : ℝ} (hz : z ≠ 0) :
    z * rowDensity e C h z = rowDensity (e + 1) C h z := by
  have hp : z * z ^ e = z ^ (e + 1) := by
    rw [zpow_add₀ hz, zpow_one]
    ring
  unfold rowDensity
  rw [show z * (z ^ e * (1 - tt z) ^ h * tt z ^ (C - 2) * (4 * |z| / (1 + z ^ 2) ^ 2)) =
    (z * z ^ e) * (1 - tt z) ^ h * tt z ^ (C - 2) * (4 * |z| / (1 + z ^ 2) ^ 2) by ring, hp]

theorem quotientMass_mul_source (p : Tuple) (t k : ℂ) (e : ℤ) :
    ∀ᵐ z : ℝ, (z : ℂ) * quotientMass p t k e z = quotientMass p t k (e + 1) z := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with z hz
  have hh := rowDensity_mul_source (e - 1) (p.C.toNat + 1) (p.h.toNat - 1) hz
  have hh' := congrArg (fun a : ℝ => (a : ℂ)) hh
  rw [show e - 1 + 1 = e by omega] at hh'
  unfold quotientMass
  push_cast at hh' ⊢
  rw [show e + 1 - 1 = e by omega]
  linear_combination weight t k z * (1 / 2 : ℂ) * hh'

theorem integrable_linearQuotientMass {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Integrable (fun z : ℝ => ((z : ℂ) - 1) * quotientMass p t k e z) := by
  apply ((integrable_quotientMass hp t k (e + 1) (by omega) (by omega)).sub
    (integrable_quotientMass hp t k e he (by omega))).congr
  filter_upwards [quotientMass_mul_source p t k e] with z hz
  change quotientMass p t k (e + 1) z - quotientMass p t k e z =
    ((z : ℂ) - 1) * quotientMass p t k e z
  rw [← hz]
  ring

theorem cauchy_rowMass_quadratic {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {z : ℂ} (hz : z.im ≠ 0) :
    cauchy (rowMass p t k e) z = (z - 1) ^ 2 * cauchy (quotientMass p t k e) z +
      (z - 1) * (∫ s : ℝ, quotientMass p t k e s) +
        ∫ s : ℝ, ((s : ℂ) - 1) * quotientMass p t k e s := by
  have hm := integrable_rowMass hp t k e he he'
  have hq := integrable_quotientMass hp t k e he (by omega)
  have hl := integrable_linearQuotientMass hp t k e he he'
  have heq : ∀ᵐ s : ℝ, rowMass p t k e s =
      ((s : ℂ) - 1) * (((s : ℂ) - 1) * quotientMass p t k e s) := by
    filter_upwards [rowMass_quadratic_factor hp t k e] with s hs
    rw [hs]
    ring
  rw [cauchy_affine hm hl 1 heq hz,
    cauchy_affine hl hq 1 (ae_of_all _ (fun s => rfl)) hz]
  ring

#print axioms integrable_quotientMass
#print axioms rowMass_quadratic_factor
#print axioms cauchy_rowMass_quadratic

end CatalanCore.Uniform.Decay.Machine.RH.Beta
