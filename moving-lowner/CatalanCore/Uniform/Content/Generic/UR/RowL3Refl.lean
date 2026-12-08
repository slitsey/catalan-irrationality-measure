module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflCap
public import CatalanCore.Uniform.Content.Generic.UR.RowL3
public import CatalanCore.Uniform.Content.Generic.UR.FamilyRankRefl
public import CatalanCore.Uniform.Content.Generic.UR.RowL2

@[expose] public section

/-!
# Row L3 on the reflected spine, proved on the real class matrix (ledger C32, reflected case)

`ur_L3_refl_L1`: a reflected family with a start, a generic y-class `r` (`p ∤ 2r`) with one pole slot, not
dead: the class matrix `F.reflMat` satisfies the rung relation with the first `capNRefl δ(C)` rungs `e + 2i`
(`e = netOrder δ(C) − J`), then zeros.  The cap is read from `δ(C)` and the start (`capNRefl`); it is the
window cap of [F1] Props 3.2, 3.3 on the two mirror poles, `min(L, Σ_{ξ ∈ W_a ∪ W_{−a}} (J + 1 − o_ξ)₊)`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic Finset

section Final

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

lemma rungsCap_getElem_lin (F : NodeFamily) (d : NodeDatum) (c h : ℕ)
    (hF : ¬(F.reflection = true ∧ d.Parity ∧ F.L2Case)) (i : ℕ) (hi : i < (rungsCap F d c h).length) :
    (rungsCap F d c h)[i] = cappedRung (fun i : ℕ => d.level + 2 * (i : ℤ))
      (min c (listLen F d h)) i := by
  have hb : baseRungs F d h = lin d.level (listLen F d h) := by
    unfold baseRungs
    rw [if_neg hF]
  have e : rungsCap F d c h =
      lin d.level (min c (listLen F d h)) ++ List.replicate (tailLen F d c h) 0 := by
    unfold rungsCap
    rw [hb, take_lin]
  revert hi
  rw [e]
  intro hi
  unfold cappedRung
  by_cases h1 : i < min c (listLen F d h)
  · rw [if_pos h1, List.getElem_append_left (by simp [lin]; omega)]
    exact getElem_ariL _ _ _ _
  · rw [if_neg h1, List.getElem_append_right (by simp [lin]; omega)]
    simp

lemma rungsL3_refl (F : NodeFamily) (hF : F.reflection = true) (d : NodeDatum) (h : ℕ) :
    rungsL3 F d h = rungsCap F d (capNRefl F d) h := by
  unfold rungsL3 capL3
  rw [if_pos hF]

lemma rungsCap_getElem_lin2 (F : NodeFamily) (d : NodeDatum) (c h : ℕ)
    (hF : F.reflection = true ∧ d.Parity ∧ F.L2Case) (i : ℕ) (hi : i < (rungsCap F d c h).length) :
    (rungsCap F d c h)[i] = cappedRung (fun i : ℕ => d.level + 1 + 4 * ((i / 2 : ℕ) : ℤ))
      (min c (listLen F d h)) i := by
  have hb : baseRungs F d h = lin2 d.level (listLen F d h) := by
    unfold baseRungs
    rw [if_pos hF]
  have e : rungsCap F d c h =
      lin2 d.level (min c (listLen F d h)) ++ List.replicate (tailLen F d c h) 0 := by
    unfold rungsCap
    rw [hb, take_lin2]
  revert hi
  rw [e]
  intro hi
  unfold cappedRung
  by_cases h1 : i < min c (listLen F d h)
  · rw [if_pos h1, List.getElem_append_left (by simp [lin2]; omega)]
    exact getElem_ariL _ _ _ _
  · rw [if_neg h1, List.getElem_append_right (by simp [lin2]; omega)]
    simp

/-- **Row L3 on the reflected spine, for any monotone base list.**  The base relation `hbase` (the first-order
list of the class: `e + 2i`, or `e + 1 + 4⌊i/2⌋` on a parity class) is capped at `capNRefl δ(C)`. -/
theorem ur_L3_refl_gen (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hg : guardL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k))
    (w : ℕ → ℤ) (hw : Monotone w) (hbase : MinorRel v (fun i : Fin h => w i) (F.reflMat n p r Ω h))
    (hget : ∀ (c : ℕ) (i : ℕ) (hi : i < (rungsCap F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) c h).length),
      (rungsCap F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) c h)[i] =
        cappedRung w (min c (listLen F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h)) i) :
    RungRel v (rungsL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.reflMat n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  obtain ⟨A0, hA⟩ := Option.isSome_iff_exists.mp hg.1
  by_cases hex : ∃ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).ord a < 0
  · obtain ⟨a, ha, hord⟩ := hex
    have hL : L3Hyp v (Conf.ofFamilyRefl F n) p r a :=
      ⟨hB, hP, ha, hord, fun b hb hne => by
        by_contra hlt
        exact hne (refl_pole_unique F hF hn hp r hr hg.2.1 hb (by omega) ha hord)⟩
    obtain ⟨hcc, hcle, -⟩ := capRefl_pole F hF hn hp r hr hA hg.2.1 ha hord
    set c := capNRefl F d with hcdef
    have hdim : (Conf.ofFamilyRefl F n).poleOrd a ≤ d.dim := by
      have := rank_le_dim_refl F hF hpos hn hp r hr
      rwa [sum_poleOrd_single hL] at this
    have hlist : min c (listLen F d h) = min c h := by
      unfold listLen
      split_ifs <;> omega
    have hN : min h ((Conf.ofFamilyRefl F n).poleOrd a) ≤ (rungsCap F d c h).length := by
      rw [rungsCap_length]
      unfold listLen tailLen
      split_ifs <;> omega
    have key := ur_L3_refl_conf_gen (conf := Conf.ofFamilyRefl F n) (J := F.J) (Ω := Ω)
      (c := F.coefZ n K) (ofFamilyRefl_hpts F n) (Conf.ofFamilyRefl_ord_neg F n) hL hB' hΩ hc h
      (rungsCap F d c h).length hN c hcc w hw hbase
    rw [rungsL3_refl F hF d h]
    unfold RungRel
    have hfun : (fun i : Fin (rungsCap F d c h).length => (rungsCap F d c h).get i)
        = fun i : Fin (rungsCap F d c h).length => cappedRung w (min c h) i := by
      funext i
      rw [List.get_eq_getElem, hget c i i.2, hlist]
    rw [hfun]
    exact key
  · push Not at hex
    refine minorRel_of_zero _ _ fun j hj f g => ?_
    refine reflMat_minor_eq_zero_conf F r Ω ?_ f g
    have : ∑ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).poleOrd a = 0 :=
      Finset.sum_eq_zero fun b hb => by
        unfold Conf.poleOrd
        have := hex b hb
        omega
    omega

/-- **Row L3 on the reflected spine, proved on the real class matrix** (first-order base `e + 2i`, the row of
`baseRungs` when the class has no parity symmetry). -/
theorem ur_L3_refl_L1 (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hr : ¬ (p : ℤ) ∣ 2 * r) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hg : guardL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hnp : ¬ (F.reflection = true ∧ (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity ∧ F.L2Case))
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.reflMat n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  have hsym : (Conf.ofFamilyRefl F n).netC p r = (Conf.ofFamilyRefl F n).netC p (-r) := by
    rw [netC_ofFamilyRefl_eq F hpos hn r, netC_ofFamilyRefl_eq F hpos hn (-r)]
    simp only [neg_neg, dvd_neg]
    ring
  have hlev : d.level = (Conf.ofFamilyRefl F n).netC p r - F.J := by
    have hJ : d.J = F.J := by simp [hd, NodeFamily.datum, NodeFamily.datumAt]
    unfold NodeDatum.level
    rw [hJ, netC_ofFamilyRefl F hF hpos hn hp r hr]
  have hnp' := hnp
  refine ur_L3_refl_gen F hF hpos hn hp r hr Ω h hg hB hB' hP hΩ hc
    (fun i : ℕ => d.level + 2 * (i : ℤ)) (fun i j hij => by
      have : (i : ℤ) ≤ j := by exact_mod_cast hij
      show _ + 2 * (i : ℤ) ≤ _ + 2 * (j : ℤ)
      omega) ?_ (fun c i hi => rungsCap_getElem_lin F d c h hnp i hi)
  have := reflHankel_minorRel (J := F.J) hB hB' hsym hΩ hc h
  rw [← hlev] at this
  exact this

/-- **Row L3 on the reflected spine on a parity class**: the base is the L2 list `e + 1 + 4⌊i/2⌋`, proved by
`ur_L2` (its guard is `refl ∧ Parity ∧ F.L2Case`, with the representative label `0 < r`, `2r < p`); the first `capNRefl δ(C)` rungs of it, then zeros. -/
theorem ur_L3_refl_L2 (F : NodeFamily) (hF : F.reflection = true)
    (hpos : ∀ s ∈ F.segments, 0 ≤ s.lo) {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (r : ℤ)
    (hr0 : 0 < r) (hr2 : 2 * r < p) (Ω : ℤ → ℕ → K) (h : ℕ)
    (hg : guardL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)))
    (hpar : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).Parity) (hcase : F.L2Case)
    (hB : Bulk v (Conf.ofFamilyRefl F n) p r) (hB' : Bulk v (Conf.ofFamilyRefl F n) p (-r))
    (hP : PAdicVal v p) (hΩ : ∀ a s, 0 ≤ v (Ω a s)) (hc : ∀ k, 0 ≤ v (F.coefZ n K k)) :
    RungRel v (rungsL3 F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) h) (F.reflMat n p r Ω h) := by
  set d := F.datum n ((p : ℚ) / n) ((r : ℚ) / n) with hd
  have hr : ¬ (p : ℤ) ∣ 2 * r := by
    intro hdv
    have := Int.le_of_dvd (by omega) hdv
    omega
  have hm : listLen F d h ≤ h := by unfold listLen; split_ifs <;> omega
  have h1 : MinorRel v (fun i : Fin (listLen F d h) => d.level + 1 + 4 * (((i : ℕ) / 2 : ℕ) : ℤ))
      (F.reflMat n p r Ω h) := by
    have hL2 := ur_L2 F hpos hn hp hr0 hr2 ⟨hF, hpar, hcase⟩ Ω h hB hB' hP hΩ
    unfold rungsL2 RungRel at hL2
    have hlen : (lin2 d.level (listLen F d h)).length = listLen F d h := by simp [lin2, ariL]
    refine MinorRel.of_equiv (finCongr hlen) (fun i => ?_) hL2
    change d.level + 1 + 4 * (((i : ℕ) / 2 : ℕ) : ℤ) = (lin2 d.level (listLen F d h)).get i
    rw [lin2_get]
    ring
  have h2 := MinorRel.mono_fin hm (fun i : ℕ => d.level + 1 + 4 * ((i / 2 : ℕ) : ℤ)) h1
  refine ur_L3_refl_gen F hF hpos hn hp.pos r hr Ω h hg hB hB' hP hΩ hc
    (fun i : ℕ => d.level + 1 + 4 * ((i / 2 : ℕ) : ℤ)) (fun i j hij => by
      show d.level + 1 + 4 * ((i / 2 : ℕ) : ℤ) ≤ d.level + 1 + 4 * ((j / 2 : ℕ) : ℤ)
      have : i / 2 ≤ j / 2 := Nat.div_le_div_right hij
      have : ((i / 2 : ℕ) : ℤ) ≤ ((j / 2 : ℕ) : ℤ) := by exact_mod_cast this
      omega) h2 (fun c i hi => rungsCap_getElem_lin2 F d c h ⟨hF, hpar, hcase⟩ i hi)

end Final

end CatalanCore.Uniform.Content.Generic.UR
