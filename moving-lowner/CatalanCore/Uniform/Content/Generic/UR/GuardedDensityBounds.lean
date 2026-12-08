module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensity

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Set MeasureTheory
open scoped Topology

/-- The exact reciprocal continuation supplied parametrically by a kind. -/
structure GExpr.Tail (E : GExpr) (X : ℚ) where
  start : ℚ
  period : ℚ
  terms : List RootTailTerm
  start_pos : 0 < start
  period_pos : 0 < period
  start_ge : 1 / X ≤ start
  /-- The Jacobian belongs to the integrand, rather than the physical density. -/
  agrees : ∀ u : ℝ, (start : ℝ) ≤ u →
    E.cont u⁻¹ = u ^ 2 *
      guardedTailIntegrand start period (guardedTailEmit start period terms) u

/-- The explicit full-window envelope from the approved well-formedness data. -/
structure GExpr.Envelope (E : GExpr) (X : ℚ) where
  discreteBound : ℝ
  continuumBound : ℝ
  discrete_nonneg : 0 ≤ discreteBound
  continuum_nonneg : 0 ≤ continuumBound
  continuum : ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → |E.cont x| ≤ continuumBound
  discrete : ∀ n p : ℕ, 0 < n → 0 < p → (p : ℝ) ≤ (n : ℝ) * X →
    |E.disc n p| ≤ discreteBound * (n : ℝ)

theorem gexpr_bounded (E : GExpr) {X : ℚ} (h : E.Envelope X) :
    ∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → |E.cont x| ≤ h.continuumBound :=
  h.continuum

theorem gexpr_uniform (E : GExpr) {X : ℚ} (hX : 0 < X) (h : E.Envelope X)
    (Eexc : Finset ℕ) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow (1 / (X : ℝ)) n,
      |E.disc n p - densityBulkProxy E.cont ∅ Eexc L E.disc n p| ≤
        (h.discreteBound + h.continuumBound) * (n : ℝ) := by
  classical
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro p hp
  have hx : (0 : ℝ) < X := Rat.cast_pos.mpr hX
  obtain ⟨hpp, hpw⟩ := (mem_primeWindow (one_div_pos.mpr hx) n p).mp hp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hpx : (p : ℝ) ≤ (n : ℝ) * X := by
    simpa only [one_div, inv_inv, div_eq_mul_inv, one_mul] using hpw
  unfold densityBulkProxy
  split
  · have hc := h.continuum ((p : ℝ) / n) (div_pos hpR hnR)
      ((div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hpx))
    have hd := h.discrete n p hn hpp.pos hpx
    calc
      |E.disc n p - (n : ℝ) * E.cont ((p : ℝ) / n)| ≤
          |E.disc n p| + |(n : ℝ) * E.cont ((p : ℝ) / n)| := abs_sub _ _
      _ ≤ h.discreteBound * n + (n : ℝ) * h.continuumBound := by
        rw [abs_mul, abs_of_pos hnR]
        exact add_le_add hd (mul_le_mul_of_nonneg_left hc hnR.le)
      _ = (h.discreteBound + h.continuumBound) * (n : ℝ) := by ring
  · simp only [sub_self, abs_zero]
    exact mul_nonneg (add_nonneg h.discrete_nonneg h.continuum_nonneg) hnR.le

/-- The uniform and bounded conclusions match the content consumer without conversion. -/
example (E : GExpr) {X : ℚ} (hX : 0 < X) (h : E.Envelope X)
    (Eexc : Finset ℕ) (L : ℝ)
    (consumer :
      (∀ x : ℝ, 0 < x → x ≤ (X : ℝ) → |E.cont x| ≤ h.continuumBound) →
      (∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow (1 / (X : ℝ)) n,
        |E.disc n p - densityBulkProxy E.cont ∅ Eexc L E.disc n p| ≤
          (h.discreteBound + h.continuumBound) * (n : ℝ)) → True) : True :=
  consumer (gexpr_bounded E h) (gexpr_uniform E hX h Eexc L)

#print axioms gexpr_uniform

end CatalanCore.Uniform.Content.Generic.UR

