module

public import CatalanCore.Uniform.Decay.Machine.Gas.Log.Polynomial
public import CatalanCore.Uniform.Decay.Machine.Gas.Log.Algebra
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine
open MeasureTheory Polynomial
open scoped Laplacian ContDiff

 theorem ratFun_logKernel_integral (f : RatFun) : ∃ E : Finset ℂ, ∀ a ∉ E,
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ z, Real.log ‖f.evalC z - a‖ * Δ ψ z =
      2 * Real.pi * ((∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) -
        ∑ q ∈ f.poles, (f.mult q : ℝ) * ψ q) := by
  classical
  have hq : f.denomC ≠ 0 := ((RatFunc.monic_denom f).map (algebraMap ℚ ℂ)).ne_zero
  have hcop : IsCoprime f.numC f.denomC :=
    (RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  obtain ⟨E, hE⟩ := gasLog_regularFibers f.numC f.denomC hq hcop
  refine ⟨E, fun a ha ψ hψ hc => ?_⟩
  let P : Polynomial ℂ := f.numC - C a * f.denomC
  obtain ⟨hP, hroots⟩ := hE a ha
  change P ≠ 0 at hP
  have hset : {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a} =
      (P.roots.toFinset : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨hd, hv⟩
      have he : f.numC.eval z = a * f.denomC.eval z := by
        rw [RatFun.evalC_eq, div_eq_iff hd] at hv
        exact hv
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hP).mpr
      change P.eval z = 0
      simp [P, he]
    · intro hz
      have he : P.eval z = 0 := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hz)
      refine ⟨(hroots z he).1, ?_⟩
      rw [RatFun.evalC_eq, div_eq_iff (hroots z he).1]
      exact sub_eq_zero.mp (by simpa [P] using he)
  have hsum : (∑ᶠ z ∈ {z | f.denomC.eval z ≠ 0 ∧ f.evalC z = a}, ψ z) =
      ∑ z ∈ P.roots.toFinset, (P.roots.count z : ℝ) * ψ z := by
    rw [hset, finsum_mem_coe_finset]
    apply Finset.sum_congr rfl
    intro z hz
    have he : P.eval z = 0 := (Polynomial.mem_roots hP).mp (Multiset.mem_toFinset.mp hz)
    rw [(hroots z he).2]
    simp
  have heq : (fun z => Real.log ‖f.evalC z - a‖ * Δ ψ z) =ᵐ[volume]
      (fun z => Real.log ‖P.eval z‖ * Δ ψ z - Real.log ‖f.denomC.eval z‖ * Δ ψ z) := by
    filter_upwards [P.roots.toFinset.finite_toSet.countable.ae_notMem volume,
      f.denomC.roots.toFinset.finite_toSet.countable.ae_notMem volume] with z hz hd
    have hpn : P.eval z ≠ 0 := by
      intro he
      exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr he))
    have hdn : f.denomC.eval z ≠ 0 := by
      intro he
      exact hd (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr he))
    have he : f.evalC z - a = P.eval z / f.denomC.eval z := by
      rw [RatFun.evalC_eq]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
    rw [he, norm_div, Real.log_div (norm_ne_zero_iff.mpr hpn) (norm_ne_zero_iff.mpr hdn), sub_mul]
  rw [integral_congr_ae heq, integral_sub (gasLog_poly_integrable P ψ hψ hc)
    (gasLog_poly_integrable f.denomC ψ hψ hc),
    logPolynomial_integral P hP ψ hψ hc, logPolynomial_integral f.denomC hq ψ hψ hc,
    hsum]
  simp only [RatFun.poles, RatFun.mult]
  ring

end CatalanCore.Uniform.Decay.Machine
#print axioms CatalanCore.Uniform.Decay.Machine.ratFun_logKernel_integral
