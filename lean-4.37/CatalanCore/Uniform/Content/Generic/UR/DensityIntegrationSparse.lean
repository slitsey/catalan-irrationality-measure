module

public import CatalanCore.Uniform.Content.Generic.UR.DensityIntegration

@[expose] public section

/-! Integrate a bounded density using a sparse compact comparison. -/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

/-- Replace only the bulk scores by the exact scaled density. -/
noncomputable def densityBulkProxy (Φ : ℝ → ℝ) (S E : Finset ℕ) (L : ℝ)
    (cp : ℕ → ℕ → ℝ) (n p : ℕ) : ℝ := by
  classical
  exact if p ∉ S ∧ p ∉ E ∧ L * (n : ℝ) < (p : ℝ) ^ 2
    then (n : ℝ) * Φ ((p : ℝ) / n) else cp n p

theorem density_integrate_sparse {xmax : ℚ} (hx : 0 < xmax) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : 1 / (K : ℚ) ≤ xmax) {Φ : ℝ → ℝ}
    (cd : CellData Φ) (td : TailData (fun u : ℝ => Φ (1 / u)) K)
    {C₀ : ℝ} (hbd : ∀ x : ℝ, 0 < x → x ≤ xmax → |Φ x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (S E : Finset ℕ) (lam : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hE : ∀ p ∈ E, p.Prime)
    (hlam : ∀ p ∈ S, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (hlamQ : ∀ p ∈ S, ∃ q : ℚ, lam p = q) {L C D : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ S → (p ∈ E ∨ (p : ℝ) ^ 2 ≤ L * n) →
      (p : ℝ) ≤ n * xmax → |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    let a := 1 / (xmax : ℝ)
    let δ n p := cp n p - densityBulkProxy Φ S E L cp n p
    (∀ᶠ n : ℕ in atTop, ∀ p ∈ primeWindow a n, |δ n p| ≤ D * (n : ℝ)) →
    (∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℕ, ∃ bad : ℕ → Finset ℕ, ∀ᶠ n : ℕ in atTop, (bad n).card ≤ B ∧
        ∀ p ∈ primeWindow a n, (n : ℝ) * b ≤ p → p ∉ bad n → |δ n p| ≤ ε * (n : ℝ)) →
    Tendsto (contentSum a cp) atTop
      (𝓝 ((∫ x in Ioo 0 (xmax : ℝ), Φ x) + ∑ p ∈ S, lam p * Real.log (p : ℝ))) ∧
    (∫ x in Ioo 0 (xmax : ℝ), Φ x) + ∑ p ∈ S, lam p * Real.log (p : ℝ) ∈ closedForm := by
  classical
  intro a δ hsize hcompact
  have hxR : (0 : ℝ) < xmax := Rat.cast_pos.mpr hx
  let proxy := densityBulkProxy Φ S E L cp
  obtain ⟨hlim, hForm⟩ := density_integrate hx hK1 hK cd td hbd proxy S E lam hS hE
    (fun p hp => (hlam p hp).congr fun n => by simp [proxy, densityBulkProxy, hp]) hlamQ
    (D := 0) hL hC le_rfl
    (fun n p _ hpS hpE hb _ => by simp [proxy, densityBulkProxy, hpS, hpE, hb])
    (fun n p hp hpS hbad hpx => by
      have he : ¬ (p ∉ S ∧ p ∉ E ∧ L * (n : ℝ) < (p : ℝ) ^ 2) := fun h =>
        hbad.elim h.2.1 (not_le.mpr h.2.2)
      simpa only [proxy, densityBulkProxy, ite_eq_right he] using hexc n p hp hpS hbad hpx)
  have ha : 0 < a := one_div_pos.mpr hxR
  have hd := contentSum_tendsto_zero_of_compact_comparison_sparse ha hD δ hsize hcompact
  have ht := hlim.add hd
  rw [add_zero] at ht
  refine ⟨ht.congr fun n => ?_, hForm⟩
  change contentSum a proxy n + contentSum a δ n = contentSum a cp n
  unfold contentSum
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by dsimp [δ, proxy]; ring

end CatalanCore.Uniform.Content.Generic.UR
