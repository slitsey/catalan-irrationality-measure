module

public import CatalanCore.Uniform.Decay.Machine.EP
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import CatalanCore.Carried.WeakLaplacian.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian

public import CatalanCore.Carried.WeakLaplacian.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

set_option linter.style.longLine false

/-! # The Laplacian of `log |f - a|`, for a rational function `f` -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory
open scoped Laplacian ContDiff

/-- `Δ log |z - a| = 2π δ_a`. -/
theorem logKernel_integral (a : ℂ) (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∫ z, Real.log ‖z - a‖ * Δ ψ z = 2 * Real.pi * ψ a := by
  have h := TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub
    (hψ.of_le (by simp)) hc a
  have heq : (fun z => Δ ψ z * TauCeti.planarNewtonianKernel (z - a)) =
      (fun z => -(2 * Real.pi)⁻¹ * (Real.log ‖z - a‖ * Δ ψ z)) := by
    funext z
    rw [TauCeti.planarNewtonianKernel_def]
    ring
  rw [heq, integral_const_mul] at h
  have hp : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hh := congrArg (fun x : ℝ => -(2 * Real.pi) * x) h
  field_simp at hh
  nlinarith

private theorem gasLog_shift (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z - a‖) := by
  have h := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-a))).mp
    (show LocallyIntegrable (fun z : ℂ => Real.log ‖z‖)
      (Measure.map (Homeomorph.addRight (-a)) volume) by
      change LocallyIntegrable (fun z : ℂ => Real.log ‖z‖)
        (Measure.map (fun z : ℂ => z + -a) volume)
      rw [map_add_right_eq_self]
      exact TauCeti.locallyIntegrable_log_norm)
  simpa [Function.comp_def, sub_eq_add_neg] using h

private theorem gasLog_poly_factor (p : Polynomial ℂ) :
    p = Polynomial.C p.leadingCoeff *
      ∏ a ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C a) ^ p.roots.count a := by
  classical
  calc p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (p := p) IsAlgClosed.card_roots_eq_natDegree).symm
    _ = _ := congrArg (Polynomial.C p.leadingCoeff * ·)
      (Finset.prod_multiset_map_count p.roots (fun a => Polynomial.X - Polynomial.C a))

theorem gasLog_poly_ae (p : Polynomial ℂ) (hp : p ≠ 0) :
    (fun z => Real.log ‖p.eval z‖) =ᵐ[volume]
      (fun z => Real.log ‖p.leadingCoeff‖ +
        ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℝ) * Real.log ‖z - a‖) := by
  classical
  filter_upwards [p.roots.toFinset.finite_toSet.countable.ae_notMem volume] with z hz
  have hza : ∀ a ∈ p.roots.toFinset, z - a ≠ 0 := by
    intro a ha he
    exact hz (sub_eq_zero.mp he ▸ ha)
  conv_lhs => rw [gasLog_poly_factor p]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
    (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (hza a ha)))]
  congr 1
  simp only [norm_prod, norm_pow]
  rw [Real.log_prod (fun a ha => pow_ne_zero _ (norm_ne_zero_iff.mpr (hza a ha)))]
  simp only [norm_pow, Real.log_pow]

theorem gasLog_poly_local (p : Polynomial ℂ) :
    LocallyIntegrable (fun z => Real.log ‖p.eval z‖) := by
  classical
  by_cases hp : p = 0
  · simp [hp, locallyIntegrable_const]
  have hs : LocallyIntegrable (fun z : ℂ => Real.log ‖p.leadingCoeff‖ +
      ∑ a ∈ p.roots.toFinset, (p.roots.count a : ℝ) * Real.log ‖z - a‖) :=
    (locallyIntegrable_const _).add (locallyIntegrable_finsetSum _ fun a _ =>
      (gasLog_shift a).smul (p.roots.count a : ℝ))
  exact hs.congr (gasLog_poly_ae p hp).symm

private theorem gasLog_bound (n d B : ℝ) (hn : 0 ≤ n) (hd : 0 < d) (hB : 0 ≤ B) :
    Real.log (1 + n / d + B) ≤ 1 + B + n + |Real.log d| := by
  have hx : 0 < 1 + n / d + B := by positivity
  have hy : 0 < 1 + B + n := by positivity
  by_cases h : 1 ≤ d
  · have hnd : n / d ≤ n := (div_le_iff₀ hd).mpr (by nlinarith)
    calc Real.log (1 + n / d + B) ≤ Real.log (1 + B + n) :=
          Real.log_le_log hx (by linarith)
      _ ≤ 1 + B + n := Real.log_le_self hy.le
      _ ≤ _ := le_add_of_nonneg_right (abs_nonneg _)
  · have hd1 : d ≤ 1 := le_of_not_ge h
    have hc : 1 + n / d + B ≤ (1 + B + n) / d := by
      apply (le_div_iff₀ hd).mpr
      have he : (1 + n / d + B) * d = (1 + B) * d + n := by field_simp; ring
      rw [he]
      nlinarith
    calc Real.log (1 + n / d + B) ≤ Real.log ((1 + B + n) / d) :=
          Real.log_le_log hx hc
      _ = Real.log (1 + B + n) - Real.log d := Real.log_div hy.ne' hd.ne'
      _ ≤ 1 + B + n + |Real.log d| := by
        linarith [Real.log_le_self hy.le, neg_le_abs (Real.log d)]

/-- The logarithmic growth of `f` is locally integrable. -/
theorem ratFun_logGrowth_local (f : RatFun) (B : ℝ) (hB : 0 ≤ B) : LocallyIntegrable fun z => Real.log (1 + ‖f.evalC z‖ + B) := by
  have hden : f.denomC ≠ 0 :=
    ((RatFunc.monic_denom f).map (algebraMap ℚ ℂ)).ne_zero
  have hm : Measurable (fun z => Real.log (1 + ‖f.evalC z‖ + B)) := by
    simp only [RatFun.evalC_eq]
    fun_prop
  have hg : LocallyIntegrable (fun z : ℂ => 1 + B + ‖f.numC.eval z‖ +
      |Real.log ‖f.denomC.eval z‖|) :=
    ((by fun_prop : Continuous (fun z : ℂ => 1 + B + ‖f.numC.eval z‖)).locallyIntegrable).add
      (fun x => (gasLog_poly_local f.denomC x).norm)
  apply hg.mono hm.aestronglyMeasurable
  filter_upwards [f.denomC.roots.toFinset.finite_toSet.countable.ae_notMem volume] with z hz
  have hd : f.denomC.eval z ≠ 0 := by
    intro he
    exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hden).mpr he))
  have hn : 0 ≤ Real.log (1 + ‖f.evalC z‖ + B) :=
    Real.log_nonneg (by linarith [norm_nonneg (f.evalC z)])
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (by positivity)]
  rw [RatFun.evalC_eq, norm_div]
  exact gasLog_bound _ _ B (norm_nonneg _) (norm_pos_iff.mpr hd) hB

end CatalanCore.Uniform.Decay.Machine

#print axioms CatalanCore.Uniform.Decay.Machine.logKernel_integral
#print axioms CatalanCore.Uniform.Decay.Machine.ratFun_logGrowth_local
