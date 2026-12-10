module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityTraceControl
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBadPrimes

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity Filter
open scoped Topology

/-- The compact O(1) comparison, with finite root tubes derived from stable-zero syntax. -/
theorem GExpr.compact_error_control (E : GExpr) (env : List ℤ) (b : ℝ) (X : ℚ) (hb : 0 < b)
    (htie : E.ZeroTies X env) :
    ∃ C : ℝ, 0 ≤ C ∧ TubeControl (fun n p =>
      0 < n → 0 < p → b ≤ (p : ℝ) / n → (p : ℝ) / n ≤ (X : ℝ) →
        |E.discAt env n p - (n : ℝ) * E.contAt env ((p : ℝ) / n)| ≤ C) := by
  obtain ⟨C, hC, hc⟩ := E.exists_budget_bound env b (X : ℝ) hb
  refine ⟨C, hC, ?_⟩
  apply (E.trace_control env b X hb htie).imp
  intro n p h hn hp hbx hxX
  exact (E.trace_error env n p hn hp (h hn hp hbx hxX)).trans (hc ((p : ℝ) / n) hbx hxX)

/-- Explicit bad primes, with the prescribed sum of 2ceil(R)+1 budgets, and O(1) compact error. -/
theorem gexpr_sparse_tubes (E : GExpr) {X : ℚ} (h : E.WFCore X)
    (Eexc : Finset ℕ) (L b : ℝ) (hb : 0 < b) :
    ∃ gs : List (ℝ × ℝ), (∀ g ∈ gs, 0 ≤ g.2) ∧ ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, (guardBadPrimes (1 / (X : ℝ)) gs n).card ≤
        (gs.map fun g => rootTubeBudget g.2).sum) ∧
      ∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow (1 / (X : ℝ)) n,
        (n : ℝ) * b ≤ p → p ∉ guardBadPrimes (1 / (X : ℝ)) gs n →
          |E.disc n p - densityBulkProxy E.cont ∅ Eexc L E.disc n p| ≤ C := by
  classical
  obtain ⟨C, hC, hcontrol⟩ := E.compact_error_control [] b X hb h.ties
  obtain ⟨gs, hR, he⟩ := hcontrol
  refine ⟨gs, hR, C, hC, fun n => guardBadPrimes_card _ gs n hR, ?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  intro p hp hpb hpbad
  have hxR : (0 : ℝ) < X := Rat.cast_pos.mpr h.window_pos
  obtain ⟨hpp, hpw⟩ := (mem_primeWindow (one_div_pos.mpr hxR) n p).mp hp
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hpx : (p : ℝ) ≤ (n : ℝ) * X := by
    simpa only [one_div, inv_inv, div_eq_mul_inv, one_mul] using hpw
  have hxX : (p : ℝ) / n ≤ (X : ℝ) :=
    (div_le_iff₀ hnR).mpr (by simpa only [mul_comm] using hpx)
  have hbx : b ≤ (p : ℝ) / n :=
    (le_div_iff₀ hnR).mpr (by simpa only [mul_comm] using hpb)
  have hpout : p ∉ rootTubes gs n := by
    intro hmem
    exact hpbad (Finset.mem_filter.mpr ⟨hp, hmem⟩)
  have herr : |E.disc n p - (n : ℝ) * E.cont ((p : ℝ) / n)| ≤ C := by
    simpa only [GExpr.disc, GExpr.cont] using hn p hpout hn0 hpp.pos hbx hxX
  unfold densityBulkProxy
  split
  · exact herr
  · simpa only [sub_self, abs_zero] using hC

/-- Generic Theorem B in exactly the content consumer's hSparse form. -/
theorem gexpr_sparse (E : GExpr) {X : ℚ} (h : E.WFCore X) (Eexc : Finset ℕ) (L : ℝ) :
    ∀ b > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ M : ℕ, ∃ bad : ℕ → Finset ℕ,
      ∀ᶠ n : ℕ in atTop, (bad n).card ≤ M ∧
        ∀ p ∈ primeWindow (1 / (X : ℝ)) n, (n : ℝ) * b ≤ p → p ∉ bad n →
          |E.disc n p - densityBulkProxy E.cont ∅ Eexc L E.disc n p| ≤ ε * n := by
  intro b hb ε hε
  obtain ⟨gs, hR, C, hC, hcard, he⟩ := gexpr_sparse_tubes E h Eexc L b hb
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  have hN' : C < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  refine ⟨(gs.map fun g => rootTubeBudget g.2).sum, guardBadPrimes (1 / (X : ℝ)) gs, ?_⟩
  filter_upwards [he, eventually_ge_atTop N] with n hn hNn
  refine ⟨hcard n, ?_⟩
  intro p hp hpb hpbad
  have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hNn
  have hmul : (N : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hnR hε.le
  have hCe : C ≤ ε * (n : ℝ) := hN'.le.trans (by simpa only [mul_comm] using hmul)
  exact (hn p hp hpb hpbad).trans hCe

#print axioms GExpr.compact_error_control
#print axioms gexpr_sparse_tubes
#print axioms gexpr_sparse

end CatalanCore.Uniform.Content.Generic.UR
