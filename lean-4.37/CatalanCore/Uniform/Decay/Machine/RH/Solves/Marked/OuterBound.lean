module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneNorm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Normalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem phase_bounded_near_real {P : Parameters} (C : Curve P) (e : ℝ) :
    ∃ M > (0 : ℝ), ∀ᶠ z in 𝓝 (e : ℂ), ∀ a, ‖phase C a z‖ ≤ M := by
  let M : ℝ := 1 + ∑ a : Fin 4, ‖C.g a e‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hMa (a : Fin 4) : ‖C.g a e‖ < M := by
    have hs : ‖C.g a e‖ ≤ ∑ b : Fin 4, ‖C.g b e‖ :=
      Finset.single_le_sum (fun b _ => norm_nonneg (C.g b e)) (Finset.mem_univ a)
    dsimp [M]
    linarith
  have hU : ∀ᶠ z in 𝓝 (e : ℂ), ∀ a, 0 ≤ z.im → ‖C.g a z‖ ≤ M := by
    rw [Filter.eventually_all]
    intro a
    have hc := (C.g_cont a (e : ℂ) (by simp)).norm
    have hh := hc.eventually (Iio_mem_nhds (hMa a))
    rw [eventually_nhdsWithin_iff] at hh
    filter_upwards [hh] with z hz him
    exact (hz him).le
  have ht : Tendsto (star : ℂ → ℂ) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
    simpa using continuous_star.tendsto (e : ℂ)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hU, ht.eventually hU] with z hz hs a
  unfold phase
  split_ifs with him
  · exact hz a him
  · rw [norm_star]
    exact hs a (by simpa using neg_nonneg.mpr (le_of_not_ge him))

theorem outer_norms_of_phase_bound {P : Parameters} (C : Curve P) (j : ℕ) (z : ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hz : ∀ a, ‖phase C a z‖ ≤ M) :
    ‖outer C j z‖ ≤ Real.exp ((P.n0 * j : ℝ) * M) ∧
      ‖(outer C j z)⁻¹‖ ≤ Real.exp ((P.n0 * j : ℝ) * M) := by
  let d : Fin 4 → ℂ := fun a => Complex.exp (((P.n0 * j : ℝ) : ℂ) * phase C a z) *
    (![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a
  have hd (a : Fin 4) : d a ≠ 0 := by
    fin_cases a <;> simp [d, freePhase, Complex.exp_ne_zero]
  have hf (a : Fin 4) : ‖(![1, freePhase C j, 1, 1] : Fin 4 → ℂ) a‖ = 1 := by
    fin_cases a <;> simp [freePhase_norm]
  have hre (a : Fin 4) : (phase C a z).re ≤ M := (Complex.re_le_norm _).trans (hz a)
  have hneg (a : Fin 4) : -(phase C a z).re ≤ M := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hz a))
  have hm : (0 : ℝ) ≤ (P.n0 * j : ℝ) := by positivity
  change ‖diagonal d‖ ≤ _ ∧ ‖(diagonal d)⁻¹‖ ≤ _
  constructor
  · rw [Matrix.linfty_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro a
    simp only [d, norm_mul, Complex.norm_exp, hf, mul_one, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hre a) hm)
  · rw [StepsProof.diagonal_inv d hd, Matrix.linfty_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
    intro a
    simp only [norm_inv, d, norm_mul, Complex.norm_exp, hf, mul_one, ← Real.exp_neg,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Real.exp_le_exp.mpr
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hneg a) hm

theorem outer_exponential_bound_near_real {P : Parameters} (C : Curve P) (e : ℝ) :
    ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 (e : ℂ), ∀ j : ℕ,
      ‖outer C j z‖ ≤ Real.exp (c * j) ∧ ‖(outer C j z)⁻¹‖ ≤ Real.exp (c * j) := by
  obtain ⟨M, hM, hb⟩ := phase_bounded_near_real C e
  refine ⟨((P.n0 : ℝ) + 1) * M, by positivity, ?_⟩
  filter_upwards [hb] with z hz j
  have hn : ((P.n0 * j : ℝ) * M) ≤ (((P.n0 : ℝ) + 1) * M) * j := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hM.le hj]
  have hE := Real.exp_le_exp.mpr hn
  exact ⟨(outer_norms_of_phase_bound C j z hM.le hz).1.trans hE,
    (outer_norms_of_phase_bound C j z hM.le hz).2.trans hE⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
