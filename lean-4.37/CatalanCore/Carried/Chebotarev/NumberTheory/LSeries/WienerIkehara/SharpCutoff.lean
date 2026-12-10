/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

The Wiener--Ikehara statement is from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a.
This adapter uses the vendored CatalanPNT theorem and Tau Ceti's Chebyshev bound.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.LSeries.WienerIkehara.Chebyshev
public import CatalanCore.Carried.Chebotarev.Analysis.Asymptotics.Sum.Window
public import PrimeNumberTheoremAnd.Catalan.Wiener

public section

open Complex Filter Topology

namespace TauCeti.LSeries

private theorem cumsum_succ_eq_sum_Icc {E : Type*} [AddCommMonoid E]
    {f : ℕ → E} (hf : f 0 = 0) (N : ℕ) :
    CatalanPNT.cumsum f (N + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  have hsplit : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : 0 ∉ Finset.Icc 1 N := by simp
  rw [CatalanPNT.cumsum, Nat.range_succ_eq_Icc_zero, hsplit, Finset.sum_insert hnot, hf,
    zero_add]

variable {a : ℕ → ℝ} {F G : ℂ → ℂ} {κ : ℝ}

/-- **The Wiener--Ikehara theorem.** Let `a n ≥ 0` have Dirichlet series with sum `F s` on
`Re s > 1`, and let `G` be continuous on `Re s ≥ 1` with `G s = F s - κ / (s - 1)` on `Re s > 1`.
Then `x⁻¹ ∑_{1 ≤ n ≤ x} a n → κ` as `x → ∞`. -/
theorem wienerIkehara (ha : 0 ≤ a)
    (hF : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (a n : ℂ)) s (F s))
    (hG : ContinuousOn G {s : ℂ | 1 ≤ s.re})
    (hGF : ∀ s : ℂ, 1 < s.re → G s = F s - κ / (s - 1)) :
    Tendsto (fun x : ℝ ↦ x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 κ) := by
  change ∀ n : ℕ, (0 : ℝ) ≤ a n at ha
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else a n
  have hb0 : b 0 = 0 := by simp [b]
  have hba {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) : b n = a n :=
    ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)
  have hb : 0 ≤ b := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact hb0.ge
    · change 0 ≤ b n
      simpa only [b, ite_eq_right hn] using ha n
  have hbterm (s : ℂ) (n : ℕ) :
      LSeries.term (fun n ↦ (b n : ℂ)) s n = LSeries.term (fun n ↦ (a n : ℂ)) s n := by
    by_cases hn : n = 0 <;> simp [b, hn, LSeries.term_def]
  have hFb (s : ℂ) (hs : 1 < s.re) :
      LSeriesHasSum (fun n ↦ (b n : ℂ)) s (F s) := by
    have h := hF s hs
    unfold LSeriesHasSum at h ⊢
    rw [show LSeries.term (fun n ↦ (b n : ℂ)) s =
        LSeries.term (fun n ↦ (a n : ℂ)) s from funext (hbterm s)]
    exact h
  obtain ⟨C₀, hC₀⟩ := exists_sum_Icc_le_mul_of_isBigO
    (isBigO_sum_Icc_norm_id_of_boundary (a := fun n ↦ (a n : ℂ)) (A := κ)
      (fun n ↦ by simpa using ha n) hG (fun z hz ↦ by rw [hGF z hz, (hF z hz).LSeries_eq])
      (fun σ hσ ↦ (hF σ (by simpa using hσ)).LSeriesSummable))
  let C := max C₀ 0
  have hbNorm0 : ‖(b 0 : ℂ)‖ = 0 := by simp [hb0]
  have hcum : ∀ N : ℕ, CatalanPNT.cumsum (fun k : ℕ ↦ ‖(b k : ℂ)‖) N ≤ C * N := by
    intro N
    cases N with
    | zero => simp [CatalanPNT.cumsum]
    | succ N =>
      rw [cumsum_succ_eq_sum_Icc hbNorm0,
        Finset.sum_congr rfl (fun n hn ↦ congrArg (fun v : ℝ ↦ ‖(v : ℂ)‖) (hba hn))]
      exact (hC₀ N).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg N)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ N)
          (le_max_right _ _)))
  have hsum (σ : ℝ) (hσ : 1 < σ) : Summable (CatalanPNT.nterm (fun n ↦ (b n : ℂ)) σ) := by
    simpa only [← CatalanPNT.nterm_eq_norm_term] using
      (hFb σ (by simpa using hσ)).LSeriesSummable.norm
  have hNat := CatalanPNT.WienerIkeharaTheorem' (A := κ) hb hsum ⟨C, hcum⟩ hG
    (fun s hs ↦ by
      change G s = LSeries (fun n ↦ (b n : ℂ)) s - κ / (s - 1)
      rw [(hFb s hs).LSeries_eq]
      exact hGF s hs)
  have hCutoff : Tendsto (fun x : ℝ ↦ ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hRatio : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).add
        (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0))
  have hMain := (hNat.comp hCutoff).mul hRatio
  rw [mul_one] at hMain
  apply hMain.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hden : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, cumsum_succ_eq_sum_Icc hb0,
    Finset.sum_congr rfl (fun n hn ↦ hba hn)]
  field_simp [hden, (zero_lt_one.trans_le hx).ne']

end TauCeti.LSeries

#print axioms TauCeti.LSeries.wienerIkehara