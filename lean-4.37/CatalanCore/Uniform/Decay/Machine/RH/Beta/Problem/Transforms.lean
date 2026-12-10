module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.MassIntegrability
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.EntryIntegrability
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Separated

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology Complex

noncomputable def tau (z : ℝ) : ℝ := (z + z⁻¹) / 2

noncomputable def rowMass (p : Tuple) (t k : ℂ) (e : ℤ) (z : ℝ) : ℂ :=
  weight t k z * (rowDensity e p.C.toNat p.h.toNat z : ℂ)

noncomputable def rowCauchy (p : Tuple) (t k : ℂ) (e : ℤ) (τ : ℂ) : ℂ :=
  cauchyAlong volume (fun z : ℝ => (tau z : ℂ)) (rowMass p t k e) τ

theorem integrable_rowMass {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) : Integrable (rowMass p t k e) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  have hC0 : 0 ≤ p.C := by omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hf : Integrable (rowDensity e p.C.toNat p.h.toNat) :=
    integrable_rowDensity_of_lower_bound (by omega) (by omega) (by omega)
  exact integrable_weight_mul hf.ofReal t k

theorem measurable_tau : Measurable (fun z : ℝ => (tau z : ℂ)) := by
  unfold tau
  fun_prop

theorem differentiableOn_rowCauchy {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    DifferentiableOn ℂ (rowCauchy p t k e) {τ | τ.im ≠ 0} := by
  intro τ hτ
  have hd : ∀ᵐ z : ℝ, |τ.im| ≤ ‖(tau z : ℂ) - τ‖ := by
    apply ae_of_all
    intro z
    simpa only [sub_im, ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((tau z : ℂ) - τ)
  exact (hasDerivAt_cauchyAlong measurable_tau.aestronglyMeasurable
    (integrable_rowMass hp t k e he he') (abs_pos.mpr hτ) hd).differentiableAt.differentiableWithinAt

theorem ae_tau_abs_ge_one : ∀ᵐ z : ℝ, 1 ≤ |tau z| := by
  have hn : ∀ᵐ z : ℝ, z ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have heq : {a : ℝ | a = 0} = ({0} : Set ℝ) := by ext a; simp
    rw [heq]
    exact measure_singleton 0
  filter_upwards [hn] with z hz
  have hs := sq_nonneg (z - z⁻¹)
  have he : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hsq : 1 ≤ tau z ^ 2 := by unfold tau; nlinarith
  nlinarith [sq_abs (tau z), abs_nonneg (tau z)]

theorem analyticAt_rowCauchy_real {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    {x : ℝ} (hx : |x| < 1) : AnalyticAt ℂ (rowCauchy p t k e) (x : ℂ) := by
  have hd : ∀ᵐ z : ℝ, 1 - |x| ≤ ‖(tau z : ℂ) - (x : ℂ)‖ := by
    filter_upwards [ae_tau_abs_ge_one] with z hz
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ht : |tau z| ≤ |tau z - x| + |x| := by
      calc
        |tau z| = |(tau z - x) + x| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    linarith
  exact analyticAt_cauchyAlong measurable_tau.aestronglyMeasurable
    (integrable_rowMass hp t k e he he') (sub_pos.mpr hx) hd

#print axioms differentiableOn_rowCauchy
#print axioms analyticAt_rowCauchy_real

end CatalanCore.Uniform.Decay.Machine.RH.Beta
