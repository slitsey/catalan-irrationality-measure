module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Product

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open Filter Topology Set

/-- Multiplying componentwise power bounds adds the allowed orders. -/
theorem norm_product_le_rpow (f : Fin 4 → ℂ) (a C : Fin 4 → ℝ) {r : ℝ}
    (hr : 0 < r) (hf : ∀ k, ‖f k‖ ≤ C k * r ^ a k) :
    ‖∏ k, f k‖ ≤ (∏ k, |C k|) * r ^ (∑ k, a k) := by
  calc
    ‖∏ k, f k‖ = ∏ k, ‖f k‖ := norm_prod _ _
    _ ≤ ∏ k, |C k| * r ^ a k := by
      apply Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
      intro k _
      exact (hf k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hr.le _))
    _ = (∏ k, |C k|) * r ^ (∑ k, a k) := by
      rw [Finset.prod_mul_distrib, Real.rpow_sum_of_pos hr]

/-- Eventual componentwise power bounds multiply uniformly. -/
theorem norm_product_eventually_le_rpow {α : Type*} (L : Filter α)
    (f : Fin 4 → α → ℂ) (r : α → ℝ) (a : Fin 4 → ℝ)
    (hr : ∀ᶠ z in L, 0 < r z)
    (hf : ∀ k, ∃ C : ℝ, ∀ᶠ z in L, ‖f k z‖ ≤ C * r z ^ a k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in L, ‖∏ k, f k z‖ ≤ C * r z ^ (∑ k, a k) := by
  choose C hC using hf
  refine ⟨∏ k, |C k|, Finset.prod_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  filter_upwards [hr, Filter.eventually_all.mpr hC] with z hz hzf
  exact norm_product_le_rpow (fun k => f k z) a C hz hzf

/-- The total allowed order is minus one half at each simple end and zero at the
remaining two ends. -/
theorem end_order_sum (e : Ends) (p : ℝ × (Fin 4 → ℝ)) (hp : p ∈ e.endOrder) :
    (∑ k, p.2 k) = if p.1 = -1 ∨ p.1 = 1 then 0 else -(1 / 2 : ℝ) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := e.order
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_succ] <;> constructor <;> linarith

/-- The four infinity orders add to minus three, independently of the size shift. -/
theorem infty_order_sum (v : ℤ) :
    (∑ k, ((![v - 1, 0, -1, -v - 1] : Fin 4 → ℤ) k : ℝ)) = -3 := by
  simp [Fin.sum_univ_succ]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


