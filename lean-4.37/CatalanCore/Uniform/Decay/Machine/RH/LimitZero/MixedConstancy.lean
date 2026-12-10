module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.MixedContinuation
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Constancy

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- The normalized mixed products have constant maximum norm. -/
theorem normalizedMixed_norm_const (e : Ends) (v : ℤ)
    (w w' : Fin 9 → Fin 4 → ℂ → ℂ) (f f' : Fin 4 → ℂ → ℂ)
    (u : Fin 9 → Fin 4 → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hu : ∀ I k, ‖u I k‖ = 1) (hw' : ∀ I k z, w' I k z = u I k * w I k z)
    (hf : e.LimitRow v w f) (hf' : e.LimitRow v w' f') :
    ∀ z : ℂ, z.im ≠ 0 → ∀ y : ℂ, y.im ≠ 0 →
      ‖normalizedMixed e f f' z‖ = ‖normalizedMixed e f f' y‖ := by
  apply eq_off_real_of_locally_norm (endSet e) (fun z => ‖normalizedMixed e f f' z‖)
    (fun p hp => endSet_im e hp) (normalizedMixed_locally_norm e v w w' f f' u hw hprod hu hw' hf hf')
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := exists_endOrder_of_mem_endSet e hp
    apply eventually_pi_norm_bounded (𝓝 (q.1 : ℂ)) (fun z : ℂ => z.im ≠ 0)
    intro k
    exact normalizedProduct_bound_at_end e (mixedRow f f' k) (mixedRow_ends e v w w' f f' hf hf' k) q hq
  · apply eventually_pi_norm_bounded (Bornology.cobounded ℂ) (fun z : ℂ => z.im ≠ 0)
    intro k
    exact normalizedProduct_bound_at_infty e v (mixedRow f f' k) (mixedRow_infty e v w w' f f' hf hf' k)

/-- A mixed product is the component ratio times the second row's product. -/
theorem mixed_product_eq_ratio (f f' : Fin 4 → ℂ → ℂ) (k : Fin 4) (z : ℂ)
    (hn : f' k z ≠ 0) :
    (∏ j, mixedRow f f' k j z) = (f k z / f' k z) * (∏ j, f' j z) := by
  classical
  calc
    (∏ j, mixedRow f f' k j z) = ∏ j, (if j = k then f k z / f' k z else 1) * f' j z := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j
        simp only [mixedRow, if_pos rfl]
        exact (div_mul_cancel₀ _ hn).symm
      · simp only [mixedRow, if_neg hj, one_mul]
    _ = (∏ j : Fin 4, if j = k then f k z / f' k z else 1) * (∏ j, f' j z) := Finset.prod_mul_distrib
    _ = (f k z / f' k z) * (∏ j, f' j z) := by simp

/-- The normalized mixed coordinate is the squared ratio times the normalized
product of the second row. -/
theorem normalizedMixed_eq_ratio (e : Ends) (f f' : Fin 4 → ℂ → ℂ)
    (k : Fin 4) (z : ℂ) (hn : f' k z ≠ 0) :
    normalizedMixed e f f' z k = (f k z / f' k z) ^ 2 * normalizedProduct e f' z := by
  unfold normalizedMixed normalizedProduct
  rw [mixed_product_eq_ratio f f' k z hn]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
