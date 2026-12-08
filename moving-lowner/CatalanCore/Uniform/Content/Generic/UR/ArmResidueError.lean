module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFibreCopied
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Copied

open Finset

private noncomputable def armIntegerStrip (x : ℝ) (B : ℕ) : Finset ℤ :=
  Icc ⌈x - B⌉ ⌊x + B⌋

private theorem armIntegerStrip_card (x : ℝ) (B : ℕ) :
    (armIntegerStrip x B).card ≤ 2 * B + 1 := by
  rw [armIntegerStrip, Int.card_Icc]
  have hl := Int.le_ceil (x - (B : ℝ))
  have hu := Int.floor_le (x + (B : ℝ))
  have hh : ⌊x + (B : ℝ)⌋ - ⌈x - (B : ℝ)⌉ + 1 ≤ ((2 * B + 1 : ℕ) : ℤ) := by
    exact_mod_cast (show (⌊x + (B : ℝ)⌋ : ℝ) - (⌈x - (B : ℝ)⌉ : ℝ) + 1 ≤
      ((2 * B + 1 : ℕ) : ℝ) from by push_cast; linarith only [hl, hu])
  apply Int.toNat_le.mpr
  omega

/-- Discard integer representatives in a bounded margin of a cut, and every
representative containing a deleted physical label. -/
noncomputable def armResidueBad (cuts : Finset ℚ) (r p B : ℕ) (deleted : List ℕ) : Finset ℤ :=
  (cuts.biUnion fun x => armIntegerStrip ((r : ℝ) * (x : ℝ)) B) ∪
    deleted.toFinset.image fun t => ((t % p : ℕ) : ℤ)

theorem armResidueBad_card (cuts : Finset ℚ) (r p B : ℕ) (deleted : List ℕ) :
    (armResidueBad cuts r p B deleted).card ≤ cuts.card * (2 * B + 1) + deleted.length := by
  classical
  rw [armResidueBad]
  refine (Finset.card_union_le _ _).trans ?_
  apply Nat.add_le_add
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ cuts, (2 * B + 1) :=
        Finset.sum_le_sum fun x _ => armIntegerStrip_card ((r : ℝ) * (x : ℝ)) B
      _ = _ := by simp
  · exact Finset.card_image_le.trans (List.toFinset_card_le deleted)

theorem armResidueBad_margin {cuts : Finset ℚ} {r p B : ℕ} {deleted : List ℕ} {z : ℤ}
    (hz : z ∉ armResidueBad cuts r p B deleted) {x : ℚ} (hx : x ∈ cuts) :
    (B : ℝ) < |(z : ℝ) - (r : ℝ) * (x : ℝ)| := by
  contrapose! hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hz
  rw [armResidueBad]
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩⟩
  · linarith only [hlo]
  · linarith only [hhi]

theorem armResidueBad_not_deleted {cuts : Finset ℚ} {r p B σ j : ℕ} {deleted : List ℕ}
    (hσ : σ < p) (hgood : ((σ : ℕ) : ℤ) ∉ armResidueBad cuts r p B deleted) :
    σ + p * j ∉ deleted := by
  intro h
  apply hgood
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨σ + p * j, List.mem_toFinset.mpr h, ?_⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]

/-- Good representatives in one strict window and one parity. -/
noncomputable def armGoodResidues (r p : ℕ) (bad : Finset ℤ) (l u : ℝ) (b : ℕ) :
    Finset (Fin p) := by
  classical
  exact univ.filter fun σ => (σ.val : ℤ) ∉ bad ∧ σ.val % 2 = b ∧
    (r : ℝ) * l < (σ.val : ℝ) ∧ (σ.val : ℝ) < (r : ℝ) * u

theorem armGoodResidues_card {r p b : ℕ} (hp : 0 < p) (hb : b < 2) {l u : ℝ}
    (h₀ : 0 ≤ l) (hlu : l ≤ u) (h₁ : (r : ℝ) * u ≤ p) (bad : Finset ℤ) :
    (r : ℝ) * (u - l) / 2 - ((bad.card : ℝ) + 2) ≤
      ((armGoodResidues r p bad l u b).card : ℝ) := by
  classical
  let bad' := insert ⌊(r : ℝ) * u⌋ bad
  let T := lownerLambdaParityResidues r l u b \ bad'
  let f (s : ℤ) : Fin p := ⟨s.toNat % p, Nat.mod_lt _ hp⟩
  have hlocal (s : ℤ) (hs : s ∈ T) :
      0 ≤ s ∧ s.toNat < p ∧ f s ∈ armGoodResidues r p bad l u b := by
    obtain ⟨hsI, hsB⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hsParity, hsLo, hsHi⟩ :=
      (lownerLambdaParityResidues_mem_iff r l u (Int.natCast_nonneg b)
        (by exact_mod_cast hb)).mp hsI
    have hs₀ : 0 ≤ s := by
      exact_mod_cast (mul_nonneg (Nat.cast_nonneg r) h₀).trans hsLo.le
    have hsN : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs₀
    have hsStrict : (s : ℝ) < (r : ℝ) * u := by
      refine lt_of_le_of_ne hsHi fun he => hsB ?_
      have hfloor : s = ⌊(r : ℝ) * u⌋ := by rw [← he, Int.floor_intCast]
      change s ∈ insert ⌊(r : ℝ) * u⌋ bad
      rw [← hfloor]
      exact Finset.mem_insert_self s bad
    have hsP : s.toNat < p := by
      have h := hsStrict.trans_le h₁
      rw [← hsN, Int.cast_natCast] at h
      exact_mod_cast h
    refine ⟨hs₀, hsP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change ((s.toNat % p : ℕ) : ℤ) ∉ bad ∧ s.toNat % p % 2 = b ∧
      (r : ℝ) * l < ((s.toNat % p : ℕ) : ℝ) ∧ ((s.toNat % p : ℕ) : ℝ) < (r : ℝ) * u
    rw [Nat.mod_eq_of_lt hsP, hsN]
    have hsParNat : s.toNat % 2 = b := by
      apply Int.ofNat.inj
      change ((s.toNat % 2 : ℕ) : ℤ) = (b : ℤ)
      rw [Int.natCast_mod, hsN]
      exact hsParity
    have hsR : (s.toNat : ℝ) = (s : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) hsN
    exact ⟨fun h => hsB (Finset.mem_insert_of_mem h), hsParNat, by rwa [hsR], by rwa [hsR]⟩
  have hcard : T.card ≤ (armGoodResidues r p bad l u b).card := by
    apply Finset.card_le_card_of_injOn f (fun s hs => (hlocal s hs).2.2)
    intro s hs t ht he
    have hn := congrArg Fin.val he
    change s.toNat % p = t.toNat % p at hn
    rw [Nat.mod_eq_of_lt (hlocal s hs).2.1, Nat.mod_eq_of_lt (hlocal t ht).2.1] at hn
    rw [← Int.toNat_of_nonneg (hlocal s hs).1, ← Int.toNat_of_nonneg (hlocal t ht).1, hn]
  have herr := (abs_le.mp (lownerLambdaParityResidues_error r hlu (b : ℤ))).1
  have hraw : ((lownerLambdaParityResidues r l u b).card : ℝ) ≤
      (T.card : ℝ) + (bad'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card (s := lownerLambdaParityResidues r l u b)
      (t := bad')
  have hbad : (bad'.card : ℝ) ≤ (bad.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le (s := bad) (a := ⌊(r : ℝ) * u⌋)
  have hgood : (T.card : ℝ) ≤ (armGoodResidues r p bad l u b).card := by exact_mod_cast hcard
  linarith only [herr, hraw, hbad, hgood]

/-- Sum the retained residue counts with bounded nonnegative candidate scores.
One fixed debit pays the loss in all disjoint windows. -/
theorem armResidue_weighted_count {ι σ : Type*} [DecidableEq σ] [Fintype σ]
    (W : Finset ι) (good : ι → Finset σ) (mass : ι → ℝ) (weight : ι → ℕ)
    (score : σ → ℕ) {E : ℝ} {L : ℕ} (hE : 0 ≤ E)
    (hdisj : (W : Set ι).PairwiseDisjoint good)
    (hsize : ∀ i ∈ W, mass i - E ≤ ((good i).card : ℝ))
    (hbound : ∀ i ∈ W, weight i ≤ L)
    (hs : ∀ i ∈ W, ∀ s ∈ good i, weight i ≤ score s) :
    (∑ i ∈ W, mass i * (weight i : ℝ)) - (W.card : ℝ) * (L : ℝ) * E ≤
      ∑ s : σ, (score s : ℝ) := by
  classical
  have hlocal (i : ι) (hi : i ∈ W) :
      mass i * (weight i : ℝ) ≤ (∑ s ∈ good i, (score s : ℝ)) + (L : ℝ) * E := by
    have hcount := mul_le_mul_of_nonneg_right (hsize i hi) (Nat.cast_nonneg (weight i))
    have hcredit : ((good i).card : ℝ) * (weight i : ℝ) ≤ ∑ s ∈ good i, (score s : ℝ) := by
      calc
        _ = ∑ _ ∈ good i, (weight i : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun s hsi => by exact_mod_cast hs i hi s hsi
    have herror := mul_le_mul_of_nonneg_right
      (show (weight i : ℝ) ≤ L by exact_mod_cast hbound i hi) hE
    nlinarith only [hcount, hcredit, herror]
  have hsum := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  have hroom : (∑ i ∈ W, ∑ s ∈ good i, (score s : ℝ)) ≤ ∑ s : σ, (score s : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  linarith only [hsum, hroom]

#print axioms armGoodResidues_card
#print axioms armResidue_weighted_count
#print axioms armResidueBad_card
#print axioms armResidueBad_margin

end CatalanCore.Uniform.Content.Generic.UR
