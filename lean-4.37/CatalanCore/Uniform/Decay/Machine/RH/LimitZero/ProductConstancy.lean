module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Constancy
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.EndpointBounds
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.InfinityBounds

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- The normalized product has constant modulus off the real line. -/
theorem normalizedProduct_norm_const (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hf : e.LimitRow v w f) :
    ∀ z : ℂ, z.im ≠ 0 → ∀ y : ℂ, y.im ≠ 0 →
      ‖normalizedProduct e f z‖ = ‖normalizedProduct e f y‖ := by
  apply eq_off_real_of_locally_norm (endSet e) (fun z => ‖normalizedProduct e f z‖)
    (fun p hp => endSet_im e hp) (normalizedProduct_locally_norm e v w f hw hprod hf)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := exists_endOrder_of_mem_endSet e hp
    exact normalizedProduct_bound_at_end e f hf.ends q hq
  · exact normalizedProduct_bound_at_infty e v f hf.infty

/-- A nonzero solution has no zero in any component off the real line. -/
theorem component_ne_zero (e : Ends) (v : ℤ)
    (w : Fin 9 → Fin 4 → ℂ → ℂ) (f : Fin 4 → ℂ → ℂ)
    (hw : ∀ I, ∀ x ∈ e.interval I, ∀ k, AnalyticAt ℂ (w I k) x ∧ w I k x ≠ 0)
    (hprod : ∀ I, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ k, w I k x = c)
    (hf : e.LimitRow v w f) (h0 : ∃ z k, z.im ≠ 0 ∧ f k z ≠ 0) :
    ∀ k z, z.im ≠ 0 → f k z ≠ 0 := by
  obtain ⟨z0, hz0, hp0⟩ := exists_product_ne_zero_above e v w f hw hf h0
  have hn0 : normalizedProduct e f z0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp0) (endPolynomial_ne_zero_of_nonreal e (ne_of_gt hz0))
  have hnorm := normalizedProduct_norm_const e v w f hw hprod hf
  intro k z hz
  have hn : normalizedProduct e f z ≠ 0 := by
    intro hh
    have heq := hnorm z hz z0 (ne_of_gt hz0)
    rw [hh, norm_zero] at heq
    exact hn0 (norm_eq_zero.mp heq.symm)
  have hp : (∏ j, f j z) ≠ 0 := by
    intro hh
    apply hn
    simp only [normalizedProduct, hh, zero_pow (by decide : 2 ≠ 0), zero_mul]
  exact (Finset.prod_ne_zero_iff.mp hp) k (Finset.mem_univ k)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero
