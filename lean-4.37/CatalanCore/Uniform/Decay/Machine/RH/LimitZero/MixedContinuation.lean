module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Mixed

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Coordinatewise preservation of norms up to a permutation preserves the maximum norm. -/
theorem pi_norm_eq_of_perm (s : Equiv.Perm (Fin 4)) (a b : Fin 4 → ℂ)
    (h : ∀ k, ‖a k‖ = ‖b (s k)‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
    intro k
    rw [h k]
    exact norm_le_pi_norm b (s k)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro k
    obtain ⟨j, rfl⟩ := s.surjective k
    rw [← h j]
    exact norm_le_pi_norm a j

/-- The four mixed products, normalized together, are locally the norm of an
analytic vector across every interval. -/
theorem normalizedMixed_locally_norm (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') (x : ℂ) (hx : x ∉ endSet e) :
    ∃ F : ℂ → (Fin 4 → ℂ), AnalyticAt ℂ F x ∧
      ∀ᶠ z in 𝓝 x, z.im ≠ 0 → ‖normalizedMixed e f f' z‖ = ‖F z‖ := by
  classical
  by_cases hxim : x.im = 0
  · have hxeq : x = (x.re : ℂ) := by apply Complex.ext <;> simp [hxim]
    rw [hxeq] at hx ⊢
    obtain ⟨I, hI⟩ := exists_interval_of_not_mem_endSet e x.re hx
    choose F hF hFeq using hf.jump I x.re hI
    choose G hG hGeq using hf'.jump I x.re hI
    obtain ⟨c, hc, hcw⟩ := product_weights_eventually_constant e w hw hprod I x.re hI
    let A : ℂ → Fin 4 → ℂ := fun z k => (∏ j, if j = k then F j z else G j z) ^ 2 * endPolynomial e z
    have hA : AnalyticAt ℂ A (x.re : ℂ) := by
      apply AnalyticAt.pi
      intro k
      apply AnalyticAt.mul _ (analyticAt_endPolynomial e _)
      apply AnalyticAt.pow _ 2
      apply Finset.analyticAt_fun_prod Finset.univ
      intro j _
      by_cases hj : j = k
      · simpa only [if_pos hj] using hF j
      · simpa only [if_neg hj] using hG j
    refine ⟨A, hA, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hFeq, Filter.eventually_all.mpr hGeq, hcw] with z hz hz' hzw hznon
    rcases lt_or_gt_of_ne hznon with hneg | hpos
    · symm
      apply pi_norm_eq_of_perm (Ends.sheet I)
      intro k
      have hn := mixed_product_jump_norm (Ends.sheet I) (fun j => f j z) (fun j => f' j z)
        (fun j => F j z) (fun j => G j z) (fun j => w I j z) (u I)
        (fun j => (hz j).2 hneg |>.symm)
        (fun j => by rw [← (hz' j).2 hneg, hw']) (hu I)
        (by rw [hzw]; exact hc) k
      simpa only [A, normalizedMixed, normalizedProduct, mixedRow, ite_apply, norm_mul, norm_pow] using
        congrArg (fun t : ℝ => t ^ 2 * ‖endPolynomial e z‖) hn
    · apply pi_norm_eq_of_perm 1
      intro k
      change ‖normalizedProduct e (mixedRow f f' k) z‖ = ‖A z k‖
      congr 1
      unfold normalizedProduct A mixedRow
      congr 2
      apply Finset.prod_congr rfl
      intro j _
      split_ifs with hj
      · exact (hz j).1 hpos
      · exact (hz' j).1 hpos
  · have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    refine ⟨normalizedMixed e f f', ?_, Filter.Eventually.of_forall (fun _ _ => rfl)⟩
    apply AnalyticAt.pi
    intro k
    apply AnalyticAt.mul _ (analyticAt_endPolynomial e x)
    apply AnalyticAt.pow _ 2
    apply Finset.analyticAt_fun_prod Finset.univ
    intro j _
    by_cases hj : j = k
    · simpa only [mixedRow, if_pos hj] using (hf.holo j).analyticOnNhd ho x hxim
    · simpa only [mixedRow, if_neg hj] using (hf'.holo j).analyticOnNhd ho x hxim

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero

