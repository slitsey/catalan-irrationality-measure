module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Cauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PairingIntegrability

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
open MeasureTheory Filter Topology Set Complex

/-- The T move divides the row mass by its real source coordinate. -/
theorem mass_T_source_relation {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    {z : ℝ} (hz : z ≠ 0) :
    rowMass p t k e z = (tau z : ℂ) * rowMass (Move.T.step p) t k e z := by
  have hC0 : 0 ≤ p.C := by rcases hp with ⟨hn,hg,h2g,hb,hq,hh,hC⟩; omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hCN' : (((p.C + 1).toNat : ℕ) : ℤ) = p.C + 1 := Int.toNat_of_nonneg (by omega)
  have hsucc : (p.C + 1).toNat = p.C.toNat + 1 := by omega
  have hC : 2 ≤ p.C.toNat := by rcases hp with ⟨hn,hg,h2g,hb,hq,hh,hC⟩; omega
  have hs := rowDensity_step e hC p.h.toNat z
  unfold rowMass
  simp only [Move.step]
  rw [hsucc, ← hs, Complex.ofReal_mul]
  have ht := congrArg Complex.ofReal (tau_mul_tt hz)
  push_cast at ht
  linear_combination -(weight t k z * (rowDensity e p.C.toNat p.h.toNat z : ℂ)) * ht

/-- The T transform differs from the old transform by its value at zero. -/
theorem rowCauchy_T_identity {p : Tuple} (hp : p.Adm) (hm : (Move.T.step p).Adm)
    (t k : ℂ) (e : ℤ) (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    {s : ℝ} (hs : |s| < 1) :
    (s : ℂ) * rowCauchy (Move.T.step p) t k e s = rowCauchy p t k e s - rowCauchy p t k e 0 := by
  have hg : Integrable (rowMass (Move.T.step p) t k e) :=
    integrable_rowMass hm t k e (by simpa only [Move.step] using he) (by simpa only [Move.step] using he')
  have hmatch : ∀ᵐ z : ℝ, rowMass p t k e z = (tau z : ℂ) * rowMass (Move.T.step p) t k e z := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    have hz0 : z ≠ 0 := by
      intro heq
      subst z
      norm_num [tau] at hz
    exact mass_T_source_relation hp t k e hz0
  have hsep : ∀ᵐ z : ℝ, 1 - |s| ≤ ‖(tau z : ℂ) - (s : ℂ)‖ := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hh : |tau z| ≤ |tau z - s| + |s| := by
      calc
        |tau z| = |(tau z - s) + s| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  have hsep0 : ∀ᵐ z : ℝ, 1 ≤ ‖(tau z : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ae_tau_abs_ge_one
  exact cauchyAlong_reciprocal_source measurable_tau.aestronglyMeasurable hg hmatch
    (sub_pos.mpr hs) zero_lt_one hsep hsep0

#print axioms rowCauchy_T_identity
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Step
