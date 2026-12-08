module

public import CatalanCore.Uniform.Content.Generic.UR.Rungs
public import CatalanCore.Uniform.Content.Generic.UR.Classes

@[expose] public section

/-!
# Row L2, part 3: the cumulative window counts of a datum are the class counts up to the thresholds

`NodeDatum.cumCounts` is the list of prefix sums of the window counts `cnt (a_i, b_i]` of the elementary
order windows.  The windows tile `(T_min, T_max]` without gaps (`ChainW`), and the class points in
`(0, T_min]` are the datum's `lowCnt`, so the class count `#{y ∈ C : 0 < y ≤ T}` at a threshold `T` is
`lowCnt` plus the window counts up to `T` (`classCount_eq_low_add_sum`, `classCount_mem_cumCounts`).  The
parity guard of L2 ([ADD] Prop A.1: all level counts `#{x ≡ a : |x| ≤ T}` odd, [F1] Thm 3.1 (6): all
even) is read at every positive threshold in this form (`NodeDatum.Parity`).  No threshold is assumed
to be `0`; the thresholds are only `≥ 0`.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset

noncomputable section

/-- The windows `ws` tile the interval from `a` without gaps: each left end is the previous right end. -/
def ChainW (a : ℚ) : List (ℚ × ℚ) → Prop
  | [] => True
  | w :: ws => w.1 = a ∧ a ≤ w.2 ∧ ChainW w.2 ws

lemma chainW_le {a : ℚ} : ∀ {ws : List (ℚ × ℚ)}, ChainW a ws → ∀ w ∈ ws, a ≤ w.2 := by
  intro ws
  induction ws generalizing a with
  | nil => intro _ w hw; simp at hw
  | cons w ws ih =>
    intro hc v hv
    obtain ⟨_, h2, h3⟩ := hc
    rcases List.mem_cons.mp hv with h | h
    · rw [h]; exact h2
    · exact le_trans h2 (ih h3 v h)

lemma chainW_of (a : ℚ) : ∀ (ws : List (ℚ × ℚ)), ws.Pairwise (fun w w' => w.2 ≤ w'.1) →
    (∀ w ∈ ws, w.1 < w.2) → (∀ w ∈ ws, w.1 = a ∨ ∃ w' ∈ ws, w'.2 = w.1) →
    (∀ w ∈ ws, a ≤ w.1) → ChainW a ws := by
  intro ws
  induction ws generalizing a with
  | nil => intros; trivial
  | cons w ws ih =>
    intro hpw hlt hcomp hge
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hwlt : w.1 < w.2 := hlt w (List.mem_cons_self)
    have hw1 : w.1 = a := by
      rcases hcomp w (List.mem_cons_self) with h | ⟨w', hw', h⟩
      · exact h
      · exfalso
        rcases List.mem_cons.mp hw' with h' | h'
        · rw [h'] at h
          linarith
        · have h1 := hhead w' h'
          have h2 := hlt w' (List.mem_cons_of_mem _ h')
          linarith
    refine ⟨hw1, by linarith, ?_⟩
    refine ih w.2 htail (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) ?_ (fun v hv => hhead v hv)
    intro v hv
    rcases hcomp v (List.mem_cons_of_mem _ hv) with h | ⟨w', hw', h⟩
    · exfalso
      have := hhead v hv
      linarith
    · rcases List.mem_cons.mp hw' with h' | h'
      · left
        rw [h'] at h
        exact h.symm
      · right
        exact ⟨w', h', h⟩

lemma scanl_windows (cnt : ℚ → ℚ → ℕ)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → cnt a b + cnt b c = cnt a c) :
    ∀ (ws : List (ℚ × ℚ)) (a : ℚ) (s : ℕ), ChainW a ws →
      ((ws.map (fun w => cnt w.1 w.2)).scanl (· + ·) s) = s :: ws.map (fun w => s + cnt a w.2) := by
  intro ws
  induction ws with
  | nil => intro a s _; simp
  | cons w ws ih =>
    intro a s hc
    obtain ⟨h1, h2, h3⟩ := hc
    have key := ih w.2 (s + cnt w.1 w.2) h3
    simp only [List.map_cons, List.scanl_cons]
    rw [key]
    simp only [List.map_cons, List.cons.injEq, true_and]
    refine ⟨by rw [h1], ?_⟩
    refine List.map_congr_left fun v hv => ?_
    have hle := chainW_le h3 v hv
    rw [h1, add_assoc, hadd a w.2 v.2 h2 hle]

/-- The least threshold is below every threshold (own name: `RowL3` has `NodeFamily.tmin_le`). -/
lemma thr_tmin_le (F : NodeFamily) {t : ℚ} (ht : t ∈ F.thresholdSet) : F.tmin ≤ t := by
  have hne : F.thresholdSet.Nonempty := ⟨t, ht⟩
  unfold NodeFamily.tmin
  rw [dif_pos hne]
  exact Finset.min'_le _ _ ht

lemma exists_window_right (F : NodeFamily) {t : ℚ} (ht : t ∈ F.thresholdSet) (htm : F.tmin < t) :
    ∃ w ∈ F.windowEnds, w.2 = t := by
  have hm : F.tmin ∈ F.thresholdSet := F.tmin_mem ⟨t, ht⟩
  have hne : (F.thresholdSet.filter (· < t)).Nonempty :=
    ⟨F.tmin, Finset.mem_filter.mpr ⟨hm, htm⟩⟩
  have hw : F.windowOf t = some ((F.thresholdSet.filter (· < t)).max' hne, t) := by
    unfold NodeFamily.windowOf
    rw [dif_pos hne]
  exact ⟨_, List.mem_filterMap.mpr ⟨t, by rw [Finset.mem_sort]; exact ht, hw⟩, rfl⟩

/-- The windows tile `[T_min, T_max]` without gaps, starting at the least threshold. -/
lemma chainW_windowEnds (F : NodeFamily) : ChainW F.tmin F.windowEnds := by
  refine chainW_of F.tmin _ F.windowEnds_pairwise (fun w hw => (NodeFamily.mem_windowEnds hw).1) ?_ ?_
  · intro w hw
    obtain ⟨_, hwl, _, _⟩ := NodeFamily.mem_windowEnds hw
    rcases (thr_tmin_le F hwl).eq_or_lt with h | h
    · left; exact h.symm
    · right; exact exists_window_right F hwl h
  · intro w hw
    exact thr_tmin_le F (NodeFamily.mem_windowEnds hw).2.1

/-- The class counts of consecutive windows add up (`Cls ∩ (a, c] = Cls ∩ (a, b] ⊔ Cls ∩ (b, c]`). -/
lemma classCount_add {x : ℚ} (hx : 0 < x) (refl : Bool) (β : ℚ) {a b c : ℚ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    classCount refl β x a b + classCount refl β x b c = classCount refl β x a c := by
  unfold classCount
  have hu : Cls refl β x ∩ Set.Ioc a c =
      (Cls refl β x ∩ Set.Ioc a b) ∪ (Cls refl β x ∩ Set.Ioc b c) := by
    rw [← Set.inter_union_distrib_left, Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  have hd : Disjoint (Cls refl β x ∩ Set.Ioc a b) (Cls refl β x ∩ Set.Ioc b c) := by
    rw [Set.disjoint_left]
    rintro y ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
    linarith
  have hf1 : (Cls refl β x ∩ Set.Ioc a b).Finite := by
    cases refl
    · rw [Cls_false]; exact finite_Cls1_inter_Ioc hx β a b
    · rw [Cls_true, Set.union_inter_distrib_right]
      exact (finite_Cls1_inter_Ioc hx β a b).union (finite_Cls1_inter_Ioc hx (-β) a b)
  have hf2 : (Cls refl β x ∩ Set.Ioc b c).Finite := by
    cases refl
    · rw [Cls_false]; exact finite_Cls1_inter_Ioc hx β b c
    · rw [Cls_true, Set.union_inter_distrib_right]
      exact (finite_Cls1_inter_Ioc hx β b c).union (finite_Cls1_inter_Ioc hx (-β) b c)
  rw [hu, Set.ncard_union_eq hd hf1 hf2]

/-- Sum of the window counts over the windows ending at or below `T`, for `T` the start of the
chain or the right end of a window. -/
lemma sum_filter_chain (cnt : ℚ → ℚ → ℕ)
    (hadd : ∀ a b c, a ≤ b → b ≤ c → cnt a b + cnt b c = cnt a c) :
    ∀ (ws : List (ℚ × ℚ)) (a : ℚ), ChainW a ws → ∀ T : ℚ, a ≤ T →
      (T = a ∨ ∃ w ∈ ws, w.2 = T) →
      ((ws.filter (fun w => decide (w.2 ≤ T))).map (fun w => cnt w.1 w.2)).sum = cnt a T := by
  have hz : ∀ a, cnt a a = 0 := fun a => by
    have := hadd a a a le_rfl le_rfl
    omega
  intro ws
  induction ws with
  | nil =>
    intro a _ T haT hT
    rcases hT with h | ⟨w, hw, _⟩
    · subst h; simp [hz]
    · simp at hw
  | cons w ws ih =>
    intro a hc T haT hT
    obtain ⟨h1, h2, h3⟩ := hc
    by_cases hw : w.2 ≤ T
    · have hT' : T = w.2 ∨ ∃ w' ∈ ws, w'.2 = T := by
        rcases hT with h | ⟨w', hw', h⟩
        · left; subst h; linarith
        · rcases List.mem_cons.mp hw' with h' | h'
          · left; rw [← h, h']
          · right; exact ⟨w', h', h⟩
      have key := ih w.2 h3 T hw hT'
      simp only [List.filter_cons, decide_eq_true hw, if_true, List.map_cons, List.sum_cons, key]
      rw [← h1]
      exact hadd _ _ _ (by rw [h1]; exact h2) hw
    · push_neg at hw
      have hall : ws.filter (fun w' => decide (w'.2 ≤ T)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w' hw'
        have := chainW_le h3 w' hw'
        simp only [decide_eq_true_eq, not_le]
        linarith
      have hTa : T = a := by
        rcases hT with h | ⟨w', hw', h⟩
        · exact h
        · exfalso
          rcases List.mem_cons.mp hw' with h' | h'
          · rw [h'] at h; linarith
          · have := chainW_le h3 w' h'
            linarith
      simp only [List.filter_cons, decide_eq_false (not_le.mpr hw), hall]
      simp [hTa, hz]

/-- At the least threshold (when it is `≥ 0`) the class count of `(0, T_min]` is the datum's `lowCnt`. -/
theorem classCount_tmin (F : NodeFamily) (n : ℕ) (hF : F.reflection = true) (x b : ℚ)
    (hne : F.thresholdSet.Nonempty) (h0 : 0 ≤ F.tmin) :
    classCount true b x 0 F.tmin = (F.datumAt n x b).lowCnt := by
  unfold NodeFamily.datumAt NodeFamily.lowPosCnt
  simp [hF, hne, h0]

/-- The class count of `(0, T]` at a threshold `T > T_min` has the parity of `lowCnt` plus the cumulative
window count at `T` (an entry of `cumPos` with right end `T`).  This holds for every sign of `T_min`: for
`T_min ≥ 0` it is `lowCnt + c`, and for a negative start `T_min`, `c = lowCnt + count` since the windows
also count the nodes of `(T_min, 0]`. -/
theorem classCount_mem_cumPos (F : NodeFamily) (n : ℕ) (hF : F.reflection = true) {x : ℚ}
    (hx : 0 < x) (b : ℚ) {T : ℚ} (hT : T ∈ F.thresholdSet) (hT0 : 0 < T) (htm : F.tmin < T) :
    ∃ q ∈ (F.datumAt n x b).cumPos, q.2 = T ∧
      classCount true b x 0 T % 2 = ((F.datumAt n x b).lowCnt + q.1) % 2 := by
  have hne : F.thresholdSet.Nonempty := ⟨T, hT⟩
  have hscan := scanl_windows (fun a c => classCount true b x a c)
    (fun a b' c hab hbc => classCount_add hx true b hab hbc) F.windowEnds F.tmin 0
    (chainW_windowEnds F)
  obtain ⟨w, hw, hw2⟩ := exists_window_right F hT htm
  have hcum : (F.datumAt n x b).cumCounts =
      F.windowEnds.map (fun w => 0 + classCount true b x F.tmin w.2) := by
    unfold NodeDatum.cumCounts NodeFamily.datumAt
    simp only [List.map_map, Function.comp_def]
    have : (fun w : ℚ × ℚ => (F.win n x b w.1 w.2).cnt) =
        (fun w : ℚ × ℚ => classCount true b x w.1 w.2) := by
      funext w; simp [NodeFamily.win, hF]
    rw [this, hscan]
    simp
  have hhi : (F.datumAt n x b).wins.map Win.hi = F.windowEnds.map (fun w => w.2) := by
    unfold NodeFamily.datumAt
    simp [List.map_map, Function.comp_def, NodeFamily.win]
  have hpos : (F.datumAt n x b).cumPos =
      F.windowEnds.map (fun w => (0 + classCount true b x F.tmin w.2, w.2)) := by
    unfold NodeDatum.cumPos
    rw [hcum, hhi, List.zip_map']
  refine ⟨(classCount true b x F.tmin T, T), ?_, rfl, ?_⟩
  · rw [hpos]
    exact List.mem_map.mpr ⟨w, hw, by rw [hw2, zero_add]⟩
  · have hlow := (F.datumAt n x b).lowCnt
    by_cases h0 : 0 ≤ F.tmin
    · have e1 : (F.datumAt n x b).lowCnt = classCount true b x 0 F.tmin := by
        unfold NodeFamily.datumAt NodeFamily.lowPosCnt; simp [hF, hne, h0]
      have e2 := classCount_add hx true b h0 htm.le
      simp only
      omega
    · have e1 : (F.datumAt n x b).lowCnt = classCount true b x F.tmin 0 := by
        unfold NodeFamily.datumAt NodeFamily.lowPosCnt; simp [hF, hne, h0]
      have e2 := classCount_add hx true b (not_le.mp h0).le hT0.le
      simp only
      omega

/-- **Core 1d's lemma (level counts from the datum).**  For a reflected family whose thresholds are
`≥ 0`, the class count `#{y ∈ C : 0 < y ≤ T}` at every threshold `T` is the datum's `lowCnt` plus the
window counts of the windows ending at or below `T`. -/
theorem classCount_eq_low_add_sum (F : NodeFamily) (n : ℕ) (hF : F.reflection = true) {x : ℚ}
    (hx : 0 < x) (b : ℚ) (hthr : ∀ t ∈ F.thresholdSet, 0 ≤ t) {T : ℚ} (hT : T ∈ F.thresholdSet) :
    classCount true b x 0 T = (F.datumAt n x b).lowCnt +
      (((F.datumAt n x b).wins.filter (fun w => decide (w.hi ≤ T))).map Win.cnt).sum := by
  have hne : F.thresholdSet.Nonempty := ⟨T, hT⟩
  have hm := F.tmin_mem hne
  have hmT := thr_tmin_le F hT
  have hsum := sum_filter_chain (fun a c => classCount true b x a c)
    (fun a b' c hab hbc => classCount_add hx true b hab hbc) F.windowEnds F.tmin
    (chainW_windowEnds F) T hmT (by
      rcases hmT.eq_or_lt with h | h
      · left; exact h.symm
      · right; exact exists_window_right F hT h)
  have hw : (((F.datumAt n x b).wins.filter (fun w => decide (w.hi ≤ T))).map Win.cnt) =
      ((F.windowEnds.filter (fun w => decide (w.2 ≤ T))).map
        (fun w => classCount true b x w.1 w.2)) := by
    unfold NodeFamily.datumAt
    simp only [List.filter_map, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp [NodeFamily.win, hF]
  rw [hw, hsum, ← classCount_tmin F n hF x b hne (hthr _ hm)]
  exact (classCount_add hx true b (hthr _ hm) hmT).symm

/-! ### The parity guard read at every positive threshold -/

/-- **The counts at the positive thresholds.**  If the datum satisfies `Parity`, the class counts
`#{y ∈ C : 0 < y ≤ T}` at all positive thresholds are all even, or all odd with even order at `β`, and
the start type is `1` resp. `0`. -/
theorem count_parity_of_parity (F : NodeFamily) (n : ℕ) (hF : F.reflection = true) {x : ℚ}
    (hx : 0 < x) (b : ℚ) (hP : (F.datumAt n x b).Parity) :
    ((∀ T ∈ F.thresholdSet, 0 < T → classCount true b x 0 T % 2 = 0) ∧
        ∀ s ∈ (F.datumAt n x b).startPar, s = 1) ∨
      ((∀ T ∈ F.thresholdSet, 0 < T → classCount true b x 0 T % 2 = 1) ∧
        (∀ s ∈ (F.datumAt n x b).startPar, s = 0) ∧
        (F.datumAt n x b).baseOrder % 2 = 0) := by
  have hlp : ∀ T ∈ F.thresholdSet, 0 < T → T = F.tmin → (F.datumAt n x b).lowPos := by
    intro T hT hT0 hTm w hw
    have hw' : w ∈ F.windowEnds.map (fun w => F.win n x b w.1 w.2) := hw
    obtain ⟨w', hw'', rfl⟩ := List.mem_map.mp hw'
    have h1 := thr_tmin_le F (NodeFamily.mem_windowEnds hw'').2.1
    simp only [NodeFamily.win]
    linarith
  have hcases : ∀ T ∈ F.thresholdSet, 0 < T →
      (T = F.tmin ∧ classCount true b x 0 T = (F.datumAt n x b).lowCnt) ∨
      (∃ q ∈ (F.datumAt n x b).cumPos, q.2 = T ∧
        classCount true b x 0 T % 2 = ((F.datumAt n x b).lowCnt + q.1) % 2) := by
    intro T hT hT0
    rcases (thr_tmin_le F hT).eq_or_lt with h | h
    · left
      refine ⟨h.symm, ?_⟩
      rw [← h]
      exact classCount_tmin F n hF x b ⟨T, hT⟩ (by rw [h]; exact hT0.le)
    · right
      exact classCount_mem_cumPos F n hF hx b hT hT0 h
  rcases hP with ⟨hl, hc, hs⟩ | ⟨hl, hc, hs, hb⟩
  · left
    refine ⟨fun T hT hT0 => ?_, hs⟩
    rcases hcases T hT hT0 with ⟨hTm, h⟩ | ⟨q, hq, hq2, h⟩
    · rw [h]; exact hl (hlp T hT hT0 hTm)
    · rw [h]; exact hc q hq (by rw [hq2]; exact hT0)
  · right
    refine ⟨fun T hT hT0 => ?_, hs, hb⟩
    rcases hcases T hT hT0 with ⟨hTm, h⟩ | ⟨q, hq, hq2, h⟩
    · rw [h]; exact hl (hlp T hT hT0 hTm)
    · rw [h]; exact hc q hq (by rw [hq2]; exact hT0)

end

end CatalanCore.Uniform.Content.Generic.UR
