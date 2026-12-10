module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Nonzero
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.Relative

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights

open Filter Topology Set CatalanMeasure.Parametric

/-- The constant product on each interval. -/
def productSign : Fin 9 → ℂ := ![1, -1, -1, 1, -1, 1, 1, -1, 1]

theorem productSign_norm (I : Fin 9) : ‖productSign I‖ = 1 := by fin_cases I <;> norm_num [productSign]

/-- The scalar cancellations in the physical weights. -/
theorem product_eq_productSign (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t z : ℂ) (hκ : κ ≠ 0) (ht : t ≠ 0)
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hzn : z ≠ -1) :
    ∀ I, ∏ a, weights P o parity κ t I a z = productSign I := by
  have hrow0 := offsetRow_ne_zero P o 0 hz hz1
  have hleft0 := leftWeight_ne_zero P o parity hz1 hzn
  have hright0 := rightWeight_ne_zero ht hz1 hzn
  have hL : offsetRow P o 0 z * leftWeight P o parity z ≠ 0 :=
    mul_ne_zero (offsetRow_ne_zero P o 0 hz hz1) (leftWeight_ne_zero P o parity hz1 hzn)
  have hR : offsetRow P o 0 z * rightWeight t z ≠ 0 :=
    mul_ne_zero (offsetRow_ne_zero P o 0 hz hz1) (rightWeight_ne_zero ht hz1 hzn)
  have hd0 := intervalOffsetRow_ne_zero P o 2 0 hz hz1
  have hd1 := intervalOffsetRow_ne_zero P o 2 1 hz hz1
  have hb := offsetColumn_ne_zero P o hz hz1
  intro I
  fin_cases I <;> simp [weights, productSign, Fin.prod_univ_succ]
  all_goals field_simp [hκ, hrow0, hleft0, hright0, hL, hR, hd0, hd1, hb] <;> ring

/-- None of the open intervals contains 1. -/
theorem interval_ne_one (e : Ends) (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) : x ≠ 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  intro heq
  subst x
  fin_cases I <;> norm_num [Ends.interval] at hx <;> linarith

/-- None of the open intervals contains -1. -/
theorem interval_ne_neg_one (e : Ends) (I : Fin 9) (x : ℝ) (hx : x ∈ e.interval I) : x ≠ -1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  intro heq
  subst x
  fin_cases I <;> norm_num [Ends.interval] at hx <;> linarith

/-- Only the free-swap interval contains zero. -/
theorem interval_zero (e : Ends) (I : Fin 9) (hx : (0 : ℝ) ∈ e.interval I) : I = 3 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  fin_cases I <;> simp [Ends.interval] at hx
  all_goals first | rfl | linarith

/-- The physical weights have constant unit-modulus products for every admissible interval. -/
theorem weights_product_proof (e : Ends) (P : Parameters) (o : Offset P) (parity : Fin 2)
    (κ t : ℂ) (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) :
    ∀ I, ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ x ∈ e.interval I, ∏ a, weights P o parity κ t I a x = d := by
  have hκ0 := ne_zero_of_norm_eq_one hκ
  have ht0 := ne_zero_of_norm_eq_one ht
  intro I
  refine ⟨productSign I, productSign_norm I, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst x
    have hI := interval_zero e I hx
    subst I
    simp [weights, productSign, Fin.prod_univ_succ]
    field_simp [hκ0]
  · apply product_eq_productSign P o parity κ t x hκ0 ht0
    · exact_mod_cast hx0
    · exact_mod_cast interval_ne_one e I x hx
    · have hh := interval_ne_neg_one e I x hx
      intro heq
      apply hh
      exact_mod_cast heq

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights
