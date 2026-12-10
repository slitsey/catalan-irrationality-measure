module

public import CatalanCore.Uniform.Content.Generic.UR.RowL2
public import CatalanCore.Uniform.Content.Generic.UR.FamilyFold

@[expose] public section

/-!
# Row L2 for every reflected family (no `hpos`)

`ur_L2_fold`: `ur_L2` for a reflected family with arbitrary segments, through the fold
(`UR/FamilyFold`): the datum `δ(C)`, its guard and its rungs are read on `F.fold` (the family cut to
`y > 0`), the class matrix is that of `F` (equal to that of the fold, `reflMat_fold`), and the
hypotheses `R` odd and `Bulk` are those of the configuration of `F`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

/-- The total order of the configuration is the same for `F` and its fold. -/
lemma sum_pts_ord_fold (F : NodeFamily) {n : ℕ} (hn : 0 < n) :
    ∑ b ∈ (Conf.ofFamilyRefl F.fold n).pts, (Conf.ofFamilyRefl F.fold n).ord b =
      ∑ b ∈ (Conf.ofFamilyRefl F n).pts, (Conf.ofFamilyRefl F n).ord b := by
  classical
  have h1 : ∑ b ∈ (Conf.ofFamilyRefl F.fold n).pts, (Conf.ofFamilyRefl F.fold n).ord b =
      ∑ b ∈ (Conf.ofFamilyRefl F.fold n).pts, (Conf.ofFamilyRefl F n).ord b :=
    Finset.sum_congr rfl fun b _ => Conf.ofFamilyRefl_fold_ord F hn b
  rw [h1]
  refine Finset.sum_subset (fun a ha => Conf.ofFamilyRefl_fold_pts_sub F hn ha) ?_
  intro b hb hnb
  by_contra h
  exact hnb (Conf.ofFamilyRefl_fold_pts_of_ord F hn hb h)

/-- **Row L2 for every reflected family.** -/
theorem ur_L2_fold {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) {r : ℤ} (hr0 : 0 < r)
    (hr2 : 2 * r < p)
    (hgd : guardL2 F.fold (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n))) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hpv : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) :
    RungRel v (rungsL2 F.fold (F.fold.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h)
      (F.reflMat n p r Ω h) := by
  have := ur_L2 F.fold F.fold_hpos hn hp hr0 hr2 hgd Ω h (bulk_fold F hn hB) (bulk_fold F hn hB') hpv hΩ
  rwa [NodeFamily.reflMat_fold F hn] at this

end

end CatalanCore.Uniform.Content.Generic.UR
