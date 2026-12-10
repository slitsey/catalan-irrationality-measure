module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Step.Cauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RowInfinity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open MeasureTheory Filter Topology Set Bornology

theorem cauchyAlong_add_div {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ψ f g : X → ℂ} (hψ : AEStronglyMeasurable ψ μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (a : ℂ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ᵐ u ∂μ, δ ≤ ‖ψ u-z‖) :
    cauchyAlong μ ψ (fun u => (f u+g u)/a) z =
      (cauchyAlong μ ψ f z + cauchyAlong μ ψ g z)/a := by
  have he : (fun u => ((f u+g u)/a) * (ψ u-z)⁻¹) =
      (fun u => (f u*(ψ u-z)⁻¹ + g u*(ψ u-z)⁻¹)/a) := by
    funext u
    ring
  unfold cauchyAlong
  rw [he, integral_div, integral_add (integrable_cauchyAlong hψ hf hδ hs)
    (integrable_cauchyAlong hψ hg hδ hs)]

theorem rowMass_source_mean (p : Tuple) (t k : ℂ) (e : ℤ) {s : ℝ} (hs : s ≠ 0) :
    (rowMass p t k (e+1) s + rowMass p t k (e-1) s)/2 = (tau s : ℂ)*rowMass p t k e s := by
  have hplus : s^(e+1) = s^e*s := by rw [zpow_add₀ hs, zpow_one]
  have hminus : s^(e-1) = s^e*s⁻¹ := by rw [sub_eq_add_neg, zpow_add₀ hs, zpow_neg_one]
  have hr : (rowDensity (e+1) p.C.toNat p.h.toNat s + rowDensity (e-1) p.C.toNat p.h.toNat s)/2 =
      tau s * rowDensity e p.C.toNat p.h.toNat s := by
    unfold rowDensity tau
    rw [hplus,hminus]
    ring
  have hc := congrArg Complex.ofReal hr
  push_cast at hc
  unfold rowMass
  linear_combination weight t k s * hc

theorem rowCauchy_source_mean {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g ≤ e) (he' : e < (p.n : ℤ)-p.g) {z : ℂ} (hz : z.im ≠ 0) :
    (rowCauchy p t k (e+1) z + rowCauchy p t k (e-1) z)/2 =
      z*rowCauchy p t k e z + ∫ s : ℝ, rowMass p t k e s := by
  have hp1 := integrable_rowMass hp t k (e+1) (by omega) (by omega)
  have hm1 := integrable_rowMass hp t k (e-1) (by omega) (by omega)
  have hg := integrable_rowMass hp t k e (by omega) (by omega)
  have hs : ∀ᵐ s : ℝ, |z.im| ≤ ‖(tau s : ℂ)-z‖ := by
    apply ae_of_all
    intro s
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm ((tau s : ℂ)-z)
  have hmatch : ∀ᵐ s : ℝ, (rowMass p t k (e+1) s + rowMass p t k (e-1) s)/2 =
      ((tau s : ℂ)-0)*rowMass p t k e s := by
    filter_upwards [ae_tau_abs_ge_one] with s hs
    have hs0 : s ≠ 0 := by intro heq; subst s; norm_num [tau] at hs
    simpa only [sub_zero] using rowMass_source_mean p t k e hs0
  have hA := Step.cauchyAlong_affine measurable_tau.aestronglyMeasurable hg 0 hmatch (abs_pos.mpr hz) hs
  rw [cauchyAlong_add_div measurable_tau.aestronglyMeasurable hp1 hm1 2 (abs_pos.mpr hz) hs] at hA
  simpa only [rowCauchy, sub_zero] using hA

theorem tendsto_mul_rowCauchy {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g ≤ e) (he' : e < (p.n : ℤ)-p.g) :
    Tendsto (fun z : ℂ => z*rowCauchy p t k e z)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 (-∫ s : ℝ, rowMass p t k e s)) := by
  have ht := ((tendsto_rowCauchy_zero hp t k (e+1) (by omega) (by omega)).add
    (tendsto_rowCauchy_zero hp t k (e-1) (by omega) (by omega))).div_const (2 : ℂ)
  have hh := ht.sub_const (∫ s : ℝ, rowMass p t k e s)
  simp only [zero_add, zero_div, zero_sub] at hh
  apply hh.congr'
  have him : ∀ᶠ z : ℂ in (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}), z.im ≠ 0 := by
    simp only [eventually_inf_principal]
    exact Eventually.of_forall (fun z hz => hz)
  filter_upwards [him] with z hz
  rw [rowCauchy_source_mean hp t k e he he' hz]
  ring

#print axioms tendsto_mul_rowCauchy
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

