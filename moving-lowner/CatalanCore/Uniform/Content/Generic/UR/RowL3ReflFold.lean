module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3Refl
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFold

@[expose] public section

/-!
# Row L3, every reflected family and one row for both spines (ledger C32)

A reflected family with segments below `0` is the same Conf as its fold (`F.fold`, segments cut at `0`): the
class matrix, the bulk conditions and the net orders agree (`reflMat_fold`, `bulk_fold`).  So row L3 holds for
every reflected family, with the datum read on `F.fold`.  `ur_L3_row` is the single theorem of the single row
`rowL3` (`rungsL3` branches on `F.reflection`): the class matrix is `F.l3Mat`, the one-sided class matrix
`classMatΩ` or the reflected one `reflMat`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

section Fold

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- **Row L3, reflected spine, every family** (the base row is L1). -/
theorem ur_L3_refl_L1_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hg : guardL3 F (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hnp : ¬ (F.reflection = true ∧ (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity ∧ F.L2Case))
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL3 F.fold (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h)
      (F.reflMat n p r Ω h) := by
  have := ur_L3_refl_L1 F.fold hF F.fold_hpos hn hp r hr Ω h hg hnp (bulk_fold F hn hB)
    (bulk_fold F hn hB') hP hΩ hc
  rwa [NodeFamily.reflMat_fold F hn] at this

/-- **Row L3, reflected spine, every family, on a parity class of an L2-type family**: the base is `ur_L2`
on the fold; `0 < r`, `2r < p` is the representative label. -/
theorem ur_L3_refl_L2_fold (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (r : ℤ) (hr0 : 0 < r) (hr2 : 2 * r < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hg : guardL3 F (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hpar : (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity) (hcase : F.L2Case)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL3 F.fold (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h)
      (F.reflMat n p r Ω h) := by
  have := ur_L3_refl_L2 F.fold hF F.fold_hpos hn hp r hr0 hr2 Ω h hg hpar hcase
    (bulk_fold F hn hB) (bulk_fold F hn hB') hP hΩ hc
  rwa [NodeFamily.reflMat_fold F hn] at this

/-- The family whose datum a class of `F` reads: the fold for a reflected family, `F` itself otherwise. -/
def NodeFamily.rowFam (F : NodeFamily) : NodeFamily := if F.reflection = true then F.fold else F

/-- The class matrix of row L3: the reflected y-class matrix, or the one-sided class Hankel matrix. -/
noncomputable def NodeFamily.l3Mat (F : NodeFamily) (n p : ℕ) (r : ℤ) (Ω : ℤ → ℕ → K) (h : ℕ) :
    Matrix (Fin h) (Fin h) K :=
  if F.reflection = true then F.reflMat n p r Ω h else F.classMatΩ n p r Ω h

/-- **Row L3 (ledger C32), the single theorem of the single row** `rowL3`: for a one-sided started family
(class `r/n`, x-class `−r`) and for every reflected family (generic y-class `r/n`, `p ∤ 2r`, datum read on the
fold), with one pole slot, the class matrix satisfies the rung relation with `rungsL3`: the first `capL3`
rungs of the base row, then zeros.  On a reflected parity class the base is the L2 list, whose relation for
the same matrix is `ur_L2` on the fold, under the case guard `F.L2Case`. -/
theorem ur_L3_row (F : NodeFamily) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) (Ω : ℤ → ℕ → K)
    (h : ℕ) (hg : guardL3 F (F.rowFam.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (hB1 : F.reflection = false → Bulk v (Conf.ofFamily F n) p (-r))
    (hB2 : F.reflection = true → (¬ (p : ℤ) ∣ 2 * r) ∧ Bulk v (Conf.ofFamilyRefl F n) p r ∧
      Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hlab : F.reflection = true → (F.rowFam.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity → F.L2Case →
      p.Prime ∧ 0 < r ∧ 2 * r < p) :
    RungRel v (rungsL3 F.rowFam (F.rowFam.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h)
      (F.l3Mat n p r Ω h) := by
  by_cases hF : F.reflection = true
  · have hrow : F.rowFam = F.fold := by unfold NodeFamily.rowFam; rw [if_pos hF]
    obtain ⟨hr, hB, hB'⟩ := hB2 hF
    unfold NodeFamily.l3Mat
    rw [if_pos hF]
    rw [hrow] at hg ⊢
    by_cases hpc : (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity ∧ F.L2Case
    · obtain ⟨hpr, hr0, hr2⟩ := hlab hF (by rw [hrow]; exact hpc.1) hpc.2
      exact ur_L3_refl_L2_fold F hF hn hpr r hr0 hr2 Ω h hg hpc.1 hpc.2 hB hB' hP hΩ hc
    · exact ur_L3_refl_L1_fold F hF hn hp r hr Ω h hg (fun h0 => hpc ⟨h0.2.1, h0.2.2⟩) hB hB' hP hΩ hc
  · have hF' : F.reflection = false := by simpa using hF
    have hrow : F.rowFam = F := by unfold NodeFamily.rowFam; rw [if_neg hF]
    unfold NodeFamily.l3Mat
    rw [if_neg hF]
    rw [hrow] at hg ⊢
    exact ur_L3 F hF' hn hp r Ω h hg (hB1 hF') hP hΩ hc

end Fold

end CatalanCore.Uniform.Content.Generic.UR
