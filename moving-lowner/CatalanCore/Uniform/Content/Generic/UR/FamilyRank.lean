module

public import CatalanCore.Uniform.Content.Generic.UR.FamilyForm
public import CatalanCore.Uniform.Content.Generic.UR.ClassRank

@[expose] public section

/-!
# The class rank of a node family against the datum

The number of Laurent coefficients a class form reads is `D = Σ_{a ∈ C} m_a`, `m_a = max(0, −ord a)`.
The datum's pole slots `d(β) = Σ pprof y` (`NodeDatum.poleOrder`, `NodeDatum.dim`) bound it:
`D ≤ d(β)` (`rank_le_dim`), because `max(0, −profile y) ≤ pprof y`.  So the rank bound of `UR/ClassRank` gives
the truncation of the rung list at the class rank (`listLen`) with no hypothesis.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

lemma NodeFamily.pprof_eq_of_mem_windowEnds (F : NodeFamily) {w : ℚ × ℚ} (h : w ∈ F.windowEnds)
    {y : ℚ} (h1 : w.1 < y) (h2 : y ≤ w.2) : F.pprof y = F.pprof w.2 :=
  (F.zprof_pprof_const_on_window h1 h2 (mem_windowEnds h).2.2.2).2

/-- The pole slots of the datum are the sum of `pprof` over the class nodes. -/
theorem NodeFamily.poleOrder_datumAt (F : NodeFamily) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) :
    (F.datumAt n x b).poleOrder = ∑ y ∈ F.classNodes hx b, F.pprof y := by
  have key := sort_map_windows (Cls F.reflection b x) F.pprof F.windowEnds F.windowEnds_pairwise
    (fun w _ => finite_Cls_inter_Ioc hx F.reflection b w.1 w.2)
    (fun w hw y hy => F.pprof_eq_of_mem_windowEnds hw hy.1 hy.2)
    (F.classNodes hx b) (F.mem_classNodes hx b)
  have hsum : ((((F.classNodes hx b).sort (· ≤ ·)).map F.pprof).sum) =
      ∑ y ∈ F.classNodes hx b, F.pprof y := by
    rw [(List.Perm.map F.pprof (Finset.sort_perm_toList (F.classNodes hx b) (· ≤ ·))).sum_eq,
      Finset.sum_map_toList]
  rw [← hsum, key]
  unfold NodeDatum.poleOrder NodeFamily.datumAt
  show ((F.windowEnds.map fun w => F.win n x b w.1 w.2).map
      (fun v => v.pole * (v.cnt : ℤ))).sum = _
  generalize F.windowEnds = L
  induction L with
  | nil => simp
  | cons w L ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, List.sum_replicate,
      nsmul_eq_mul, ← ih]
    simp only [NodeFamily.win_cnt_eq]
    show F.pprof w.2 * ((Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard : ℤ) + _ =
      ((Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard : ℤ) * F.pprof w.2 + _
    ring


lemma NodeFamily.pprof_nonneg (F : NodeFamily) (y : ℚ) : 0 ≤ F.pprof y := by
  unfold NodeFamily.pprof
  apply List.sum_nonneg
  intro z hz
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hz
  split_ifs with h
  · omega
  · exact le_rfl

lemma NodeFamily.pprof_eq_zero_of_notMem (F : NodeFamily) {y : ℚ} (hy : y ∉ F.support) :
    F.pprof y = 0 := by
  unfold NodeFamily.pprof
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
  have : ¬ (s.lo < y ∧ y ≤ s.hi) := fun h => hy ⟨s, hs, h⟩
  simp [this]

lemma toNat_neg_profile_le (F : NodeFamily) (y : ℚ) : (-(F.profile y)).toNat ≤ F.pprof y := by
  have h1 := F.zprof_nonneg y
  have h2 := F.pprof_nonneg y
  unfold NodeFamily.profile
  omega

/-- The class rank `D` is at most the pole slots `d(β)` of the datum. -/
theorem rank_le_dim (F : NodeFamily) (hF : F.reflection = false) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) :
    ∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a ≤
      (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).dim := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < n := by exact_mod_cast hn
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  set b : ℚ := rep1 x ((r : ℚ) / n) with hb
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := by
    simp [NodeFamily.datum, rep, hF, hb]
  -- the sum over the negated class is the sum over the positive class
  have hneg : ∑ a ∈ (Conf.ofFamily F n).cls p (-r), (Conf.ofFamily F n).poleOrd a =
      ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (Conf.ofFamilyPos F n).poleOrd j := by
    unfold Conf.ofFamily
    rw [Conf.cls_neg, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Conf.poleOrd, Conf.neg]
  rw [hneg]
  have h1 : ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (Conf.ofFamilyPos F n).poleOrd j ≤
      ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (F.pprof ((j : ℚ) / n)).toNat := by
    refine Finset.sum_le_sum fun j _ => ?_
    have := toNat_neg_profile_le F ((j : ℚ) / n)
    have h2 := F.pprof_nonneg ((j : ℚ) / n)
    show (-(F.profile ((j : ℚ) / n))).toNat ≤ _
    omega
  refine le_trans h1 ?_
  have h3 : (((∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (F.pprof ((j : ℚ) / n)).toNat : ℕ)) : ℤ) =
      ∑ j ∈ (Conf.ofFamilyPos F n).cls p r, F.pprof ((j : ℚ) / n) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Int.toNat_of_nonneg (F.pprof_nonneg _)
  have h4 := sum_class_ofFamilyPos F hF hn hp r F.pprof (fun y hy => F.pprof_eq_zero_of_notMem hy)
  have h5 := NodeFamily.poleOrder_datumAt F hx n b
  unfold NodeDatum.dim
  rw [hdat]
  have : ((∑ j ∈ (Conf.ofFamilyPos F n).cls p r, (F.pprof ((j : ℚ) / n)).toNat : ℕ) : ℤ) ≤
      (F.datumAt n x b).poleOrder := by
    rw [h3, h4, h5]
  omega

end

end CatalanCore.Uniform.Content.Generic.UR
