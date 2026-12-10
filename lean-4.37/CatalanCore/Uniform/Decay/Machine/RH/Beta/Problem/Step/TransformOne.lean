module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Transform

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Filter Topology Set Complex

/-- The second time step multiplies the row mass by its source minus one. -/
theorem mass_T₁_source_relation {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm)
    (t k : ℂ) (e : ℤ) {z : ℝ} (hz : z ≠ 0) :
    rowMass (Move.T₁.step p) t k e z = ((tau z : ℂ) - 1) * rowMass p t k e z := by
  have hdata := hp
  have hdata' := hm
  rcases hdata with ⟨hn,hg,h2g,hb,hq,hh,hC⟩
  rcases hdata' with ⟨hn',hg',h2g',hb',hq',hh',hC'⟩
  simp only [Move.step] at hn' hg' h2g' hb' hq' hh' hC'
  have hC0 : 0 ≤ p.C - 1 := by omega
  have hh0 : 0 ≤ p.h := by omega
  have hCN := Int.toNat_of_nonneg hC0
  have hCN' := Int.toNat_of_nonneg (show 0 ≤ p.C by omega)
  have hhN := Int.toNat_of_nonneg hh0
  have hhN' := Int.toNat_of_nonneg (show 0 ≤ p.h + 1 by omega)
  have hpow : p.C.toNat - 2 = ((p.C - 1).toNat - 2) + 1 := by omega
  have hsucc : (p.h + 1).toNat = p.h.toNat + 1 := by omega
  have hd : rowDensity e (p.C - 1).toNat (p.h + 1).toNat z =
      (tau z - 1) * rowDensity e p.C.toNat p.h.toNat z := by
    have ht := tau_mul_tt hz
    unfold rowDensity
    rw [hpow, hsucc, pow_succ, pow_succ]
    linear_combination -(z ^ e * (1 - tt z) ^ p.h.toNat *
      tt z ^ ((p.C - 1).toNat - 2) * (4 * |z| / (1 + z ^ 2) ^ 2)) * ht
  unfold rowMass
  simp only [Move.step]
  rw [hd, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem rowCauchy_T₁_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T₁.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    {s : ℝ} (hs : |s| < 1) :
    rowCauchy (Move.T₁.step p) t k e s =
      ((s : ℂ) - 1) * rowCauchy p t k e s + ∫ z : ℝ, rowMass p t k e z := by
  have hg := integrable_rowMass hp t k e he he'
  have hmatch : ∀ᵐ z : ℝ, rowMass (Move.T₁.step p) t k e z =
      ((tau z : ℂ) - 1) * rowMass p t k e z := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    have hz0 : z ≠ 0 := by intro heq; subst z; norm_num [tau] at hz
    exact mass_T₁_source_relation hp hm t k e hz0
  have hsep : ∀ᵐ z : ℝ, 1 - |s| ≤ ‖(tau z : ℂ) - (s : ℂ)‖ := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hh : |tau z| ≤ |tau z - s| + |s| := by
      calc
        |tau z| = |(tau z - s) + s| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  exact cauchyAlong_affine measurable_tau.aestronglyMeasurable hg 1 hmatch
    (sub_pos.mpr hs) hsep

#print axioms rowCauchy_T₁_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
