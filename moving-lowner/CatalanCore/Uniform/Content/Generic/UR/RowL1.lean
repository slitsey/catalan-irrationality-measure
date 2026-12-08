module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRank

@[expose] public section

/-!
# Row L1 (row C30): any class, rungs `e + 2i`, `e = net order − J`

Schema §3 (R2), row L1: the datum is any class (the guard is `True`); the rung list is
`e + 2i`, `i < m`, with `e = (net order of the class) − J` ([CT] Thm 2.4(1), Theorem U, [F1] Thm 3.1).
`m` is the test size `h`, or at most the class rank `d(β)` when the family truncates ([F1] A5).

Read from `δ(C)`: `J`, `wins` (through `netOrder = Σ (zero − pole)·cnt`, and through
`poleOrder` for the truncation), nothing else; in particular no coefficient sum
(`rungsL1_shape`).  Applied by Theorem UR through `LocalRow.pooled_val_ge` with `rowL1`; the
arithmetic of the cited theorem is `rowL1.Sound`.  The closed counts `n(v)`, `s(v)` are the ones WF reads.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic

/-- Row L1: the rungs `e + 2i`, `e = net order − J`, `i < listLen`. -/
def rungsL1 (F : NodeFamily) (d : NodeDatum) (h : ℕ) : List ℤ := lin d.level (listLen F d h)

/-- Row L1 of the local table: guard `True` (any class). -/
def rowL1 : LocalRow := { guard := fun _ _ => True, rungs := rungsL1 }

theorem rungsL1_length (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    (rungsL1 F d h).length = listLen F d h := by
  simp [rungsL1, lin]

/-- The `i`-th rung is `e + 2i`. -/
theorem rungsL1_getElem (F : NodeFamily) (d : NodeDatum) (h i : ℕ)
    (hi : i < (rungsL1 F d h).length) : (rungsL1 F d h)[i] = d.level + 2 * (i : ℤ) :=
  getElem_ariL _ _ _ hi

/-- `e = (Σ of the node orders) − J`, from the ordered list of node orders of the datum. -/
theorem rungsL1_eq_orderList (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL1 F d h = lin (d.orderList.sum - d.J) (listLen F d h) := by
  simp [rungsL1, NodeDatum.level_eq_orderList]

/-- The rungs are strictly increasing, with spacing two. -/
theorem rungsL1_succ (F : NodeFamily) (d : NodeDatum) (h i : ℕ)
    (hi : i + 1 < (rungsL1 F d h).length) :
    (rungsL1 F d h)[i + 1] = (rungsL1 F d h)[i]'(by omega) + 2 := by
  rw [rungsL1_getElem F d h (i + 1) hi, rungsL1_getElem F d h i (by omega)]
  push_cast
  ring

/-- **Closed count** `n(v) = min(m, ⌊(v − e)/2⌋ + 1)₊`. -/
theorem rungsL1_rcnt (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rcnt (rungsL1 F d h) v = min (listLen F d h) ((v - d.level) / 2 + 1).toNat :=
  rcnt_lin _ _ _

/-- **Closed sum** `s(v) = k e + k(k − 1)`, `k = n(v)`. -/
theorem rungsL1_rsum (F : NodeFamily) (d : NodeDatum) (h : ℕ) (v : ℤ) :
    rsum (rungsL1 F d h) v
      = (rcnt (rungsL1 F d h) v : ℤ) * d.level
        + (rcnt (rungsL1 F d h) v : ℤ) * ((rcnt (rungsL1 F d h) v : ℤ) - 1) := by
  rw [rungsL1_rcnt]
  exact rsum_lin _ _ _

/-- The row reads no coefficient sum: forgetting the `csum` fields does not change the rungs
(LOC: the rungs are functions of the combinatorial part of `δ(C)`). -/
theorem rungsL1_shape (F : NodeFamily) (d : NodeDatum) (h : ℕ) :
    rungsL1 F d.shape h = rungsL1 F d h := by
  simp [rungsL1, listLen, NodeDatum.level_shape, NodeDatum.dim_shape]

/-- The row depends on the datum through `J`, the net order and the class rank only. -/
theorem rungsL1_congr (F : NodeFamily) {d d' : NodeDatum} (h : ℕ) (hJ : d.J = d'.J)
    (hn : d.netOrder = d'.netOrder) (hd : d.dim = d'.dim) : rungsL1 F d h = rungsL1 F d' h := by
  simp [rungsL1, listLen, NodeDatum.level, hJ, hn, hd]

/-- The datum of a class read off the family: `e` is the sum of the profile over the class nodes in the
windows, in position order, minus `J` (from `orderList_datumAt`). -/
theorem level_datumAt (F : NodeFamily) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) :
    (F.datumAt n x b).level = (((F.classNodes hx b).sort (· ≤ ·)).map F.profile).sum - F.J := by
  rw [NodeDatum.level_eq_orderList, NodeFamily.orderList_datumAt F hx n b]
  rfl

/-- **Row L1 (C30), proved on the real class form.**  Let `F` be a one-sided node family at scale `n`, `p`
a prime with the class `r/n` (position class `−r`) in the bulk regime (`Bulk`: `p²` exceeds the span of the
positions and the windows), integral free constants `Λ` and integral coefficients.  Then the class Hankel
matrix of `F` (`UR/FamilyForm`, `NodeFamily.classMat`) satisfies the rung relation with the L1 rungs
`e + 2i`, `e = net order − J`, `i < listLen F δ(C) h` (the list truncated at the class rank when the family
truncates), read from the local datum `δ(C)`: every `j × j` minor is `0` or has valuation at least the sum
of some `j` of the rungs. -/
theorem ur_L1Ω {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hΩ : ∀ a s, 0 ≤ v (Ω a s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL1 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMatΩ n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  have hJ : d.J = F.J := by
    simp [hd, NodeFamily.datum, NodeFamily.datumAt]
  have hlev : d.level = (Conf.ofFamily F n).netC p (-r) - F.J := by
    unfold NodeDatum.level
    rw [hJ, netC_ofFamily F hF hn hp r]
  have hDle : ∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a ≤ d.dim :=
    rank_le_dim F hF hn hp r
  have hmin : min h (∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a) ≤
      listLen F d h := by
    unfold listLen
    split_ifs
    · omega
    · omega
  unfold rungsL1
  rw [hlev]
  exact rungRel_lin _ _ (classHankel_minorRel_len (J := F.J) hB hΩ hc (β := -r) rfl h _ hmin)

/-- **Row L1 for the twist constants** `Ω a s = c(a) Λ_s` (the previous statement, unchanged). -/
theorem ur_L1 {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} (F : NodeFamily)
    (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ) (Λ : ℕ → K) (h : ℕ)
    (hB : Bulk v (Conf.ofFamily F n) p (-r)) (hΛ : ∀ s, 0 ≤ v (Λ s))
    (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL1 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.classMat n p r Λ h) :=
  ur_L1Ω F hF hn hp r _ h hB (Omega.twist_nonneg hc hΛ) hc

end CatalanCore.Uniform.Content.Generic.UR
