module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaExtraCount

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

/-- Extras of the chosen parity in one residue, with positions measured
from the start of the alternating run. -/
def lownerLambdaExtraFibre (l p s b : ℕ) : Finset ℕ :=
  (Finset.range l).filter fun t => t % p = s ∧ t % 2 = b

theorem lownerLambda_range_parity (l b : ℕ) (hb : b < 2) :
    ((Finset.range l).filter fun k => k % 2 = b).card = (l + 1 - b) / 2 := by
  rw [← Finset.card_range ((l + 1 - b) / 2)]
  symm
  refine Finset.card_bij (fun k _ => 2 * k + b) ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _ j _ h
    omega
  · intro k hk
    obtain ⟨h₀, h₁⟩ := Finset.mem_filter.mp hk
    have hk' := Finset.mem_range.mp h₀
    exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩

/-- In an odd-prime fibre the parity alternates with the period index. -/
theorem lownerLambda_extraFibre_card (l p s b : ℕ) (hp : 0 < p) (hp₂ : p % 2 = 1)
    (hs : s < p) (hb : b < 2) :
    (lownerLambdaExtraFibre l p s b).card =
      (lownerLambdaExtraLength l p s + 1 - ((b + s % 2) % 2)) / 2 := by
  let L := lownerLambdaExtraLength l p s
  let e := (b + s % 2) % 2
  have he : e < 2 := Nat.mod_lt _ (by decide)
  rw [← lownerLambda_range_parity L e he]
  symm
  have hpar (k : ℕ) : (s + p * k) % 2 = b ↔ k % 2 = e := by
    rw [Nat.add_mod, Nat.mul_mod, hp₂, one_mul]
    dsimp only [e]
    omega
  refine Finset.card_bij (fun k _ => s + p * k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_filter.mp hk
    have hl := (lownerLambda_period_lt hp hs).mpr (Finset.mem_range.mp hk₀)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,
      by simp [Nat.add_mod, Nat.mod_eq_of_lt hs], (hpar k).mpr hk₁⟩
  · intro k _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)
  · intro t ht
    obtain ⟨ht₀, ht₁, ht₂⟩ := Finset.mem_filter.mp ht
    have hdiv := Nat.mod_add_div t p
    rw [ht₁] at hdiv
    have hl : s + p * (t / p) < l := by rw [hdiv]; exact Finset.mem_range.mp ht₀
    have hpar' : (s + p * (t / p)) % 2 = b := by rwa [hdiv]
    exact ⟨t / p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((lownerLambda_period_lt hp hs).mp hl), (hpar (t / p)).mp hpar'⟩, hdiv⟩

end CatalanCore.Uniform.Content.Generic.UR
