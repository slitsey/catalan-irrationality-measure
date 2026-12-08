module

public import CatalanCore.Uniform.Content.Generic.UR.DensityTailSample

@[expose] public section

/-! The residue-free integration step, with no size-dependent exceptional primes. -/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology Interval

namespace CatalanCore.Uniform.Content.Generic.UR

/-- At each sufficiently large fixed prime, the C04 region contains all
sufficiently large sizes, so the normalized per-prime rate vanishes. -/
theorem density_fixedPrime_rates_of_hexc (cp : ℕ → ℕ → ℝ) (S E : Finset ℕ)
    {xmax L C : ℝ} (hx : 0 < xmax) (hL : 0 < L)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ S → (p ∈ E ∨ (p : ℝ) ^ 2 ≤ L * n) →
      (p : ℝ) ≤ n * xmax → |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  filter_upwards [eventually_ge_atTop (S.sup id + 1)] with p hpS hp
  have hS : p ∉ S := fun hm => by
    have hh : p ≤ S.sup id := Finset.le_sup (f := id) hm
    omega
  apply fixedPrime_rate_zero hp
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max ((p : ℝ) ^ 2 / L) ((p : ℝ) / xmax))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hnR : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  have hpL := (div_le_iff₀ hL).mp ((le_max_left _ _).trans (hn₀.trans hnR))
  have hpx := (div_le_iff₀ hx).mp ((le_max_right _ _).trans (hn₀.trans hnR))
  exact hexc n p hp hS (Or.inr (by simpa only [mul_comm] using hpL)) hpx

/-- Integrate a cell and tail density at all ordinary primes, using the supplied C04
estimate and C48 rates. Every structural breakpoint uses the same bulk estimate. -/
theorem density_integrate {xmax : ℚ} (hx : 0 < xmax) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : 1 / (K : ℚ) ≤ xmax) {Φ : ℝ → ℝ}
    (cd : CellData Φ) (td : TailData (fun u : ℝ => Φ (1 / u)) K)
    {C₀ : ℝ} (hbd : ∀ x : ℝ, 0 < x → x ≤ xmax → |Φ x| ≤ C₀)
    (cp : ℕ → ℕ → ℝ) (S E : Finset ℕ) (lam : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (hE : ∀ p ∈ E, p.Prime)
    (hlam : ∀ p ∈ S, Tendsto (fun n : ℕ => cp n p / (n : ℝ) ^ 2) atTop (𝓝 (lam p)))
    (hlamQ : ∀ p ∈ S, ∃ q : ℚ, lam p = q)
    {L C D : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbulk : ∀ n p : ℕ, p.Prime → p ∉ S → p ∉ E → L * n < (p : ℝ) ^ 2 →
      (p : ℝ) ≤ n * xmax → |cp n p - n * Φ ((p : ℝ) / n)| ≤ D * ((n : ℝ) / p) ^ 2)
    (hexc : ∀ n p : ℕ, p.Prime → p ∉ S → (p ∈ E ∨ (p : ℝ) ^ 2 ≤ L * n) →
      (p : ℝ) ≤ n * xmax → |cp n p| * Real.log p ≤ C * ((n : ℝ) * Real.log ((n : ℝ) + 1))) :
    Tendsto (contentSum (1 / (xmax : ℝ)) cp) atTop
      (𝓝 ((∫ x in Ioo 0 (xmax : ℝ), Φ x) + ∑ p ∈ S, lam p * Real.log (p : ℝ))) ∧
    (∫ x in Ioo 0 (xmax : ℝ), Φ x) + ∑ p ∈ S, lam p * Real.log (p : ℝ) ∈ closedForm := by
  classical
  have hUnit (r : ZMod 1) : IsUnit r := by
    rw [Subsingleton.elim r (1 : ZMod 1)]
    exact isUnit_one
  have hU : unitClasses 1 = {0} := by
    ext r
    rw [mem_unitClasses, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => hUnit r⟩
  have hDvd (p : ℕ) (hp : p.Prime) (hd : p ∣ 1) : p ∈ S := by
    have he := Nat.dvd_one.mp hd
    have := hp.two_le
    omega
  have h := ur_integration_X (M := 1) hx hK1 hK (Φ := fun _ => Φ)
    (fun _ _ => cd) (fun _ _ => td) (fun _ _ => hbd) cp S lam hS hDvd hlam hlamQ E hE
    hL hC hD (fun _ => ∅) 0 (by simp) (by simp) (by simp)
    (fun n p hp hpS hpE _ => hbulk n p hp hpS hpE) hexc
  simpa [hU] using h

end CatalanCore.Uniform.Content.Generic.UR
