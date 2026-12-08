module

public import CatalanCore.Uniform.Content.Generic.UR.RowLownerLambdaExtraParity

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

private theorem lownerLambda_extraFibre_sum (m p b : ℕ) (hp : 0 < p) (hb : b < 2) :
    (∑ s ∈ Finset.range p, (lownerLambdaExtraFibre (2 * m) p s b).card) = m := by
  let E := (Finset.range (2 * m)).filter fun t => t % 2 = b
  have hmap (t : ℕ) (_ : t ∈ E) : t % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt _ hp)
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ => t % p) hmap
  have he : E.card = m := by
    change ((Finset.range (2 * m)).filter fun t => t % 2 = b).card = m
    rw [lownerLambda_range_parity (2 * m) b hb]
    omega
  calc
    _ = ∑ s ∈ Finset.range p, (E.filter fun t => t % p = s).card := by
      refine Finset.sum_congr rfl fun s _ => congrArg Finset.card ?_
      ext t
      simp [E, lownerLambdaExtraFibre, and_assoc, and_left_comm, and_comm]
    _ = E.card := hcard.symm
    _ = m := he

/-- Exactly half of the odd-length fibres favor columns. The total
column imbalance is the distance of m to the nearest p-multiple. -/
theorem lownerLambda_extra_imbalance (m p : ℕ) (hp : 0 < p) (hp₂ : p % 2 = 1) :
    (∑ s ∈ Finset.range p, ((lownerLambdaExtraFibre (2 * m) p s 1).card -
      (lownerLambdaExtraFibre (2 * m) p s 0).card)) = min (m % p) (p - m % p) := by
  let R := fun s => (lownerLambdaExtraFibre (2 * m) p s 0).card
  let C := fun s => (lownerLambdaExtraFibre (2 * m) p s 1).card
  let o := fun s => lownerLambdaExtraLength (2 * m) p s % 2
  let W := Finset.range p
  have hR : (∑ s ∈ W, R s) = m := lownerLambda_extraFibre_sum m p 0 hp (by decide)
  have hC : (∑ s ∈ W, C s) = m := lownerLambda_extraFibre_sum m p 1 hp (by decide)
  have hl (s : ℕ) (hs : s ∈ W) : 2 * (C s - R s) + R s = o s + C s := by
    have hs' : s < p := Finset.mem_range.mp hs
    have hr := lownerLambda_extraFibre_card (2 * m) p s 0 hp hp₂ hs' (by decide)
    have hc := lownerLambda_extraFibre_card (2 * m) p s 1 hp hp₂ hs' (by decide)
    change 2 * (C s - R s) + R s = o s + C s
    dsimp only [C, R, o]
    rw [hr, hc]
    omega
  have ho : (∑ s ∈ W, o s) = 2 * min (m % p) (p - m % p) := by
    rw [← lownerLambda_odd_extra_count m p hp, Finset.card_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₂ : o s < 2 := Nat.mod_lt _ (by decide)
    change o s = if o s = 1 then 1 else 0
    split <;> omega
  have hall := Finset.sum_congr rfl hl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hR, hC, ho] at hall
  change (∑ s ∈ W, (C s - R s)) = _
  omega

end CatalanCore.Uniform.Content.Generic.UR
