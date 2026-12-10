module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3
public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflConf
public import CatalanCore.Uniform.Content.Generic.UR.RowL3ReflWin

@[expose] public section

/-!
# Row L3 on the reflected spine: the cap as a function of `δ(C)` (spec §3.3)

The reflected cap of the class of the pole pair `±a` is `min(L, Σ_{ξ ∈ W_a ∪ W_{−a}} (J + 1 − o_ξ)₊)`.  By
`sum_mirror_windows` the window points are the lattice points `1 ≤ j ≤ K₀`, `j ≡ ±a`, `j ≠ |a|`, i.e. the class
nodes `y = j/n ∈ (0, A₀]` other than the pole node `y₀`.  The datum records them: `lowCnt` (the nodes in
`(0, T_min]`, regular) and, window by window, `cnt`.  The cutoff is the start `A₀` (a threshold), enlarged to
the right end of the pole window when the pole is not left of the start; the cap read from `δ(C)` is then
at least the cap of the class matrix (equal when the poles lie left of the start), and the capped rung
relation holds for every cap at least the rank bound.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic
open Finset

lemma sumRefl_map {α : Type*} (J : ℕ) (T : ℚ) (L : List α) (f : α → Win) (u : α → ℕ)
    (hu : ∀ w ∈ L, u w = if (0 < (f w).pole ∧ 0 < (f w).cnt) ∨ ¬ ((f w).hi ≤ T) then 0
      else (f w).cnt * (J + 1 - (f w).zero.toNat)) :
    (L.map u).sum = sumRefl J T (L.map f) := by
  induction L with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, sumRefl]
    rw [hu w (by simp), ih (fun w' hw' => hu w' (by simp [hw']))]

/-! ### The class nodes of a reflected datum -/

section Nodes

variable (F : NodeFamily)

lemma A0_mem_thresholdSet {A0 : ℚ} (hA : F.start = some A0) : A0 ∈ F.thresholdSet := by
  unfold NodeFamily.thresholdSet
  exact Finset.mem_union_right _ (by simp [hA])

lemma Cls_datum_iff (hF : F.reflection = true) {x : ℚ} (hx : 0 < x) (n : ℕ) (r : ℤ) (y : ℚ) :
    y ∈ Cls F.reflection (rep F.reflection x ((r : ℚ) / n)) x ↔
      (y ∈ Cls1 ((r : ℚ) / n) x ∨ y ∈ Cls1 (((-r : ℤ) : ℚ) / n) x) := by
  have h1 : rep true x (rep true x ((r : ℚ) / n)) = rep true x ((r : ℚ) / n) :=
    rep_of_mem_Lab hx true (rep_mem_Lab hx true _)
  rw [hF, mem_Cls_iff hx true y _, h1, ← mem_Cls_iff hx true y ((r : ℚ) / n), Cls_true]
  have e : (((-r : ℤ) : ℚ) / n) = -((r : ℚ) / n) := by push_cast; ring
  rw [e]
  simp only [Set.mem_union]

/-- A lattice point `j ≡ ±r (mod p)` (any sign) gives a point `|j|/n` of the class. -/
lemma abs_mem_Cls (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r a : ℤ)
    (ha : (p : ℤ) ∣ a - r) :
    (((|a| : ℤ) : ℚ) / n) ∈ Cls F.reflection (rep F.reflection ((p : ℚ) / n) ((r : ℚ) / n))
      ((p : ℚ) / n) := by
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < n := by exact_mod_cast hn
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  rw [Cls_datum_iff F hF hx n r]
  rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩
  · left; rw [e]; exact (mem_Cls1_div_iff hn hp r a).mpr ha
  · right; rw [e]
    refine (mem_Cls1_div_iff hn hp (-r) (-a)).mpr ?_
    have : -a - -r = -(a - r) := by ring
    rw [this, dvd_neg]; exact ha

/-- The class nodes with a pole profile: at most one when the datum has one pole slot. -/
lemma pole_node_unique_refl (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (r : ℤ)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) {y y0 : ℚ}
    (hy : y ∈ Cls F.reflection (rep F.reflection ((p : ℚ) / n) ((r : ℚ) / n)) ((p : ℚ) / n))
    (hy0 : y0 ∈ Cls F.reflection (rep F.reflection ((p : ℚ) / n) ((r : ℚ) / n)) ((p : ℚ) / n))
    (hpy : 0 < F.pprof y) (hpy0 : 0 < F.pprof y0) : y = y0 := by
  classical
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < n := by exact_mod_cast hn
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set b := rep F.reflection ((p : ℚ) / n) ((r : ℚ) / n) with hb
  have hdat : F.datum n ((p : ℚ) / n) ((r : ℚ) / n) = F.datumAt n ((p : ℚ) / n) b := rfl
  have hcard := poleSlots_datumAt F hx n b
  rw [hdat] at hslots
  rw [hslots, ← Finset.sum_filter, Finset.sum_const] at hcard
  have hc1 : ((F.classNodes hx b).filter fun y => 0 < F.pprof y).card = 1 := by
    simpa using hcard.symm
  have hmem : ∀ z : ℚ, z ∈ Cls F.reflection b ((p : ℚ) / n) → 0 < F.pprof z →
      z ∈ (F.classNodes hx b).filter fun y => 0 < F.pprof y := by
    intro z hz hpz
    have hsup : z ∈ F.support := by
      by_contra hns
      rw [F.pprof_eq_zero_of_notMem hns] at hpz
      exact lt_irrefl _ hpz
    obtain ⟨w, hw, hw1, hw2⟩ := F.exists_window_of_mem_support hsup
    exact Finset.mem_filter.mpr ⟨(F.mem_classNodes hx b z).mpr ⟨w, hw, hz, hw1, hw2⟩, hpz⟩
  exact Finset.card_le_one.mp (le_of_eq hc1) _ (hmem y hy hpy) _ (hmem y0 hy0 hpy0)

end Nodes

/-! ### The window cap of the reflected class, bounded by lattice nodes -/

section CapInt

variable (F : NodeFamily)

lemma zOrd_refl {n : ℕ} (hn : 0 < n) (a : ℤ) (i : ℕ) (h0 : a + (i : ℤ) ≠ 0) :
    zOrd (Conf.ofFamilyRefl F n) a i = (F.profile (((|a + (i : ℤ)| : ℤ) : ℚ) / n)).toNat := by
  unfold zOrd
  by_cases hm : a + (i : ℤ) ∈ (Conf.ofFamilyRefl F n).pts
  · rw [if_pos hm, Conf.ord_ofFamilyRefl_of_ne F n h0]
  · rw [if_neg hm]
    have : ((|a + (i : ℤ)| : ℤ) : ℚ) / n ∉ F.support := by
      intro hs
      apply hm
      have hj : |a + (i : ℤ)| ∈ (Conf.ofFamilyPos F n).pts := (Conf.mem_pts_ofFamilyPos F hn _).mpr hs
      rw [Conf.mem_pts_ofFamilyRefl]
      rcases abs_choice (a + (i : ℤ)) with e | e
      · rw [e] at hj; exact Or.inl hj
      · rw [e] at hj; exact Or.inr (Or.inl (by simpa using hj))
    rw [profile_eq_zero_of_notMem F this]
    rfl

/-- **The window cap of the mirror pair, against the lattice nodes.** -/
theorem capWin_pair_le {n p : ℕ} (hn : 0 < n) (J : ℕ) (a : ℤ) (hna : ¬ (p : ℤ) ∣ 2 * a) :
    capWin (Conf.ofFamilyRefl F n) J p a + capWin (Conf.ofFamilyRefl F n) J p (-a) ≤
      ∑ j ∈ reflNodes p a (max (F.k0 n - 1) |a|),
        (J + 1 - (F.profile ((j : ℚ) / n)).toNat) := by
  have hna1 : ¬ (p : ℤ) ∣ a := fun h => hna (dvd_mul_of_dvd_right h 2)
  have e1 : capWin (Conf.ofFamilyRefl F n) J p a =
      ∑ i ∈ winPts p (F.k0 n - 1 - a).toNat,
        (J + 1 - (F.profile (((|a + (i : ℤ)| : ℤ) : ℚ) / n)).toNat) := by
    unfold capWin
    show ∑ i ∈ winPts p (F.k0 n - 1 - a).toNat, (J + 1 - zOrd (Conf.ofFamilyRefl F n) a i) = _
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi := (Finset.mem_filter.mp hi).2
    rw [zOrd_refl F hn a i (fun h0 => hna1 (by
      have : a = -(i : ℤ) := by omega
      rw [this, dvd_neg]; exact Int.natCast_dvd_natCast.mpr hpi))]
  have e2 : capWin (Conf.ofFamilyRefl F n) J p (-a) =
      ∑ i ∈ winPts p (F.k0 n - 1 - -a).toNat,
        (J + 1 - (F.profile (((|(-a) + (i : ℤ)| : ℤ) : ℚ) / n)).toNat) := by
    unfold capWin
    show ∑ i ∈ winPts p (F.k0 n - 1 - -a).toNat, (J + 1 - zOrd (Conf.ofFamilyRefl F n) (-a) i) = _
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi := (Finset.mem_filter.mp hi).2
    rw [zOrd_refl F hn (-a) i (fun h0 => hna1 (by
      have : a = (i : ℤ) := by omega
      rw [this]; exact Int.natCast_dvd_natCast.mpr hpi))]
  rw [e1, e2]
  exact sum_mirror_windows_le p a (F.k0 n - 1)
    hna (fun j => J + 1 - (F.profile ((j : ℚ) / n)).toNat)

/-- When the pole lies left of the start (`|a| ≤ K₀`) the window cap of the mirror pair IS the node sum. -/
theorem capWin_pair_eq {n p : ℕ} (hn : 0 < n) (J : ℕ) (a : ℤ) (hna : ¬ (p : ℤ) ∣ 2 * a)
    (hK : |a| ≤ F.k0 n - 1) :
    capWin (Conf.ofFamilyRefl F n) J p a + capWin (Conf.ofFamilyRefl F n) J p (-a) =
      ∑ j ∈ reflNodes p a (F.k0 n - 1), (J + 1 - (F.profile ((j : ℚ) / n)).toNat) := by
  have hna1 : ¬ (p : ℤ) ∣ a := fun h => hna (dvd_mul_of_dvd_right h 2)
  have e1 : capWin (Conf.ofFamilyRefl F n) J p a =
      ∑ i ∈ winPts p (F.k0 n - 1 - a).toNat,
        (J + 1 - (F.profile (((|a + (i : ℤ)| : ℤ) : ℚ) / n)).toNat) := by
    unfold capWin
    show ∑ i ∈ winPts p (F.k0 n - 1 - a).toNat, (J + 1 - zOrd (Conf.ofFamilyRefl F n) a i) = _
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi := (Finset.mem_filter.mp hi).2
    rw [zOrd_refl F hn a i (fun h0 => hna1 (by
      have : a = -(i : ℤ) := by omega
      rw [this, dvd_neg]; exact Int.natCast_dvd_natCast.mpr hpi))]
  have e2 : capWin (Conf.ofFamilyRefl F n) J p (-a) =
      ∑ i ∈ winPts p (F.k0 n - 1 - -a).toNat,
        (J + 1 - (F.profile (((|(-a) + (i : ℤ)| : ℤ) : ℚ) / n)).toNat) := by
    unfold capWin
    show ∑ i ∈ winPts p (F.k0 n - 1 - -a).toNat, (J + 1 - zOrd (Conf.ofFamilyRefl F n) (-a) i) = _
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpi := (Finset.mem_filter.mp hi).2
    rw [zOrd_refl F hn (-a) i (fun h0 => hna1 (by
      have : a = (i : ℤ) := by omega
      rw [this]; exact Int.natCast_dvd_natCast.mpr hpi))]
  rw [e1, e2]
  exact sum_mirror_windows p a (F.k0 n - 1) hna hK
    (fun j => J + 1 - (F.profile ((j : ℚ) / n)).toNat)

end CapInt

/-! ### A set of class nodes below the cutoff is bounded by the datum -/

section NodeSum

variable (F : NodeFamily)

/-- **The node sum against `δ(C)`.**  A finite set `Y` of class nodes, positive, at most the cutoff `T` (a
threshold) and different from the one pole node `y₀`: the sum of `(J + 1 − o)₊` over `Y` is at most
`lowCnt · (J + 1) + Σ_{windows ≤ T, not the pole window} cnt · (J + 1 − zero)₊`. -/
theorem nodes_sum_le (hF : F.reflection = true) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) {T : ℚ}
    (hT : T ∈ F.thresholdSet) (y0 : ℚ)
    (huniq : ∀ y y' : ℚ, y ∈ Cls F.reflection b x → y' ∈ Cls F.reflection b x → 0 < F.pprof y →
      0 < F.pprof y' → y = y')
    (hy0 : y0 ∈ Cls F.reflection b x) (hy0p : 0 < F.pprof y0) (Y : Finset ℚ)
    (hY : ∀ y ∈ Y, y ∈ Cls F.reflection b x ∧ y ≠ y0 ∧ y ≤ T ∧ 0 < y) :
    ∑ y ∈ Y, (F.J + 1 - (F.profile y).toNat) ≤
      (F.datumAt n x b).lowCnt * (F.J + 1) + sumRefl F.J T (F.datumAt n x b).wins := by
  classical
  have hthr : F.thresholdSet.Nonempty := ⟨T, hT⟩
  have htmin := F.tmin_mem hthr
  set Yl := Y.filter (· ≤ F.tmin) with hYl
  set Yh := Y.filter (fun y => ¬ y ≤ F.tmin) with hYh
  rw [← Finset.sum_filter_add_sum_filter_not Y (· ≤ F.tmin)]
  refine add_le_add ?_ ?_
  · -- the low nodes
    have h1 : ∑ y ∈ Yl, (F.J + 1 - (F.profile y).toNat) ≤ ∑ y ∈ Yl, (F.J + 1) :=
      Finset.sum_le_sum fun y _ => Nat.sub_le _ _
    rw [Finset.sum_const, smul_eq_mul] at h1
    refine h1.trans (Nat.mul_le_mul_right _ ?_)
    by_cases h0 : 0 ≤ F.tmin
    swap
    · have hem : Yl.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        obtain ⟨-, -, -, hpos⟩ := hY y hy1
        exact h0 (le_of_lt (lt_of_lt_of_le hpos hy2))
      rw [hem]; exact Nat.zero_le _
    have hlow : (F.datumAt n x b).lowCnt = (Cls true b x ∩ Set.Ioc 0 F.tmin).ncard := by
      show F.lowPosCnt x b = _
      unfold NodeFamily.lowPosCnt
      rw [if_pos ⟨hF, hthr⟩, if_pos h0]
      rfl
    rw [hlow, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (by rw [← hF]; exact finite_Cls_inter_Ioc hx F.reflection b 0 F.tmin)
    intro y hy
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    obtain ⟨hc, -, -, hpos⟩ := hY y hy1
    exact ⟨by rw [← hF]; exact hc, hpos, hy2⟩
  · -- the nodes above `T_min`, window by window
    have hwin : ∀ y ∈ Yh, ∃ w ∈ F.windowEnds, w.1 < y ∧ y ≤ w.2 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact F.exists_window_of_between htmin hT (not_le.mp hy2) (hY y hy1).2.2.1
    have key := sort_map_windows (↑Yh : Set ℚ)
      (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ)) F.windowEnds F.windowEnds_pairwise
      (fun w _ => (Finset.finite_toSet Yh).subset Set.inter_subset_left)
      (fun w hw y hy => by
        show ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ) = ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ)
        rw [F.profile_eq_of_mem_windowEnds hw hy.1 hy.2,
          F.profile_eq_of_mem_windowEnds hw (NodeFamily.mem_windowEnds hw).1 le_rfl])
      Yh (fun y => by
        constructor
        · intro hy
          obtain ⟨w, hw, h1, h2⟩ := hwin y hy
          exact ⟨w, hw, Finset.mem_coe.mpr hy, h1, h2⟩
        · rintro ⟨w, hw, hy, -⟩
          exact Finset.mem_coe.mp hy)
    have hsumS : (((Yh.sort (· ≤ ·)).map
        (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ))).sum) =
        (((∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ)) : ℤ) := by
      rw [(List.Perm.map _ (Finset.sort_perm_toList Yh (· ≤ ·))).sum_eq]
      have := Finset.sum_map_toList Yh (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ))
      rw [this]; push_cast; rfl
    rw [key, flatMap_replicate_sum] at hsumS
    have hu : ∀ w ∈ F.windowEnds, ((Set.ncard ((↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2) : ℕ) : ℤ) *
        ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ) ≤
        (((if (0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) ∨ ¬ (w.2 ≤ T) then 0
          else classCount F.reflection b x w.1 w.2 * (F.J + 1 - (F.zprof w.2).toNat) : ℕ)) : ℤ) := by
      intro w hw
      have hw1 := (NodeFamily.mem_windowEnds hw).1
      by_cases hP : 0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2
      · have hz : (↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hy, h1, h2⟩
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          obtain ⟨hc, hne, -, -⟩ := hY y hy1
          have hp' : 0 < F.pprof y := by rw [F.pprof_eq_of_mem_windowEnds hw h1 h2]; exact hP.1
          exact hne (huniq y y0 hc hy0 hp' hy0p)
        rw [hz, Set.ncard_empty, if_pos (Or.inl hP)]
        simp
      · by_cases hle : w.2 ≤ T
        · rw [if_neg (by tauto)]
          have hsub : (↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2 ⊆ Cls F.reflection b x ∩ Set.Ioc w.1 w.2 := by
            intro y hy
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy.1)
            exact ⟨(hY y hy1).1, hy.2⟩
          have hnc : Set.ncard ((↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2) ≤
              classCount F.reflection b x w.1 w.2 :=
            Set.ncard_le_ncard hsub (finite_Cls_inter_Ioc hx F.reflection b w.1 w.2)
          by_cases h0 : Set.ncard ((↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2) = 0
          · rw [h0]; simp only [Nat.cast_zero, zero_mul]; exact_mod_cast Nat.zero_le _
          · have hcpos : 0 < classCount F.reflection b x w.1 w.2 := by omega
            have hpp : F.pprof w.2 = 0 := by
              have := F.pprof_nonneg w.2
              by_contra hne
              exact hP ⟨lt_of_le_of_ne this (Ne.symm hne), hcpos⟩
            have hprof : (F.profile w.2).toNat = (F.zprof w.2).toNat := by
              unfold NodeFamily.profile; rw [hpp]; simp
            rw [hprof]
            exact_mod_cast Nat.mul_le_mul_right _ hnc
        · have hz : (↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2 = ∅ := by
            ext y
            simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hy, h1, h2⟩
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
            have hyT := (hY y hy1).2.2.1
            by_cases hTw : w.1 < T
            · exact (NodeFamily.mem_windowEnds hw).2.2.2 T hT ⟨hTw, lt_of_not_ge hle⟩
            · exact absurd (lt_of_lt_of_le h1 hyT) hTw
          rw [hz, Set.ncard_empty, if_pos (Or.inr hle)]
          simp
    have hL : (∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ) ≤
        sumRefl F.J T (F.datumAt n x b).wins := by
      have hwins : (F.datumAt n x b).wins = F.windowEnds.map (fun w => F.win n x b w.1 w.2) := rfl
      rw [hwins, ← sumRefl_map F.J T F.windowEnds (fun w => F.win n x b w.1 w.2)
        (fun w => if (0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) ∨ ¬ (w.2 ≤ T) then 0
          else classCount F.reflection b x w.1 w.2 * (F.J + 1 - (F.zprof w.2).toNat))
        (fun w _ => rfl)]
      have h2 : (((∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ)) : ℤ) ≤
          ((((F.windowEnds.map (fun w => if (0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) ∨
            ¬ (w.2 ≤ T) then 0 else classCount F.reflection b x w.1 w.2 *
              (F.J + 1 - (F.zprof w.2).toNat))).sum : ℕ)) : ℤ) := by
        rw [← hsumS, Nat.cast_list_sum, List.map_map]
        exact List.sum_le_sum fun w hw => hu w hw
      exact_mod_cast h2
    exact hL


/-- **The datum sum is at most the node sum when `Y` is every class node** in `(0, T]` other than `y₀`, and the
thresholds are `≥ 0` (the windows lie in `y > 0`).  Together with `nodes_sum_le` this makes the cap read from
`δ(C)` exactly the node sum. -/
theorem nodes_sum_ge (hF : F.reflection = true) {x : ℚ} (hx : 0 < x) (n : ℕ) (b : ℚ) {T : ℚ}
    (hT : T ∈ F.thresholdSet) (h0 : 0 ≤ F.tmin) (y0 : ℚ)
    (huniq : ∀ y y' : ℚ, y ∈ Cls F.reflection b x → y' ∈ Cls F.reflection b x → 0 < F.pprof y →
      0 < F.pprof y' → y = y')
    (hy0 : y0 ∈ Cls F.reflection b x) (hy0p : 0 < F.pprof y0) (Y : Finset ℚ)
    (hY : ∀ y, y ∈ Y ↔ (y ∈ Cls F.reflection b x ∧ y ≠ y0 ∧ y ≤ T ∧ 0 < y)) :
    (F.datumAt n x b).lowCnt * (F.J + 1) + sumRefl F.J T (F.datumAt n x b).wins ≤
      ∑ y ∈ Y, (F.J + 1 - (F.profile y).toNat) := by
  classical
  have hthr : F.thresholdSet.Nonempty := ⟨T, hT⟩
  have htmin := F.tmin_mem hthr
  have hy0supp : y0 ∈ F.support := by
    by_contra hns
    rw [F.pprof_eq_zero_of_notMem hns] at hy0p
    exact lt_irrefl _ hy0p
  rw [← Finset.sum_filter_add_sum_filter_not Y (· ≤ F.tmin)]
  refine add_le_add ?_ ?_
  · -- the low nodes: exactly the class nodes of `(0, T_min]`
    have hlow : (F.datumAt n x b).lowCnt = (Cls true b x ∩ Set.Ioc 0 F.tmin).ncard := by
      show F.lowPosCnt x b = _
      unfold NodeFamily.lowPosCnt
      rw [if_pos ⟨hF, hthr⟩, if_pos h0]
      rfl
    have hset : (↑(Y.filter (· ≤ F.tmin)) : Set ℚ) = Cls true b x ∩ Set.Ioc 0 F.tmin := by
      ext y
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Ioc, hY]
      constructor
      · rintro ⟨⟨hc, -, -, hpos⟩, hle⟩
        exact ⟨by rw [← hF]; exact hc, hpos, hle⟩
      · rintro ⟨hc, hpos, hle⟩
        refine ⟨⟨by rw [hF]; exact hc, ?_, le_trans hle (F.tmin_le hT), hpos⟩, hle⟩
        rintro rfl
        exact absurd (F.tmin_lt_of_mem_support hy0supp) (not_lt.mpr hle)
    have hcard : (Y.filter (· ≤ F.tmin)).card = (F.datumAt n x b).lowCnt := by
      rw [hlow, ← hset, Set.ncard_coe_finset]
    have : ∑ y ∈ Y.filter (· ≤ F.tmin), (F.J + 1 - (F.profile y).toNat) =
        ∑ y ∈ Y.filter (· ≤ F.tmin), (F.J + 1) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [F.profile_eq_zero_of_le_tmin (Finset.mem_filter.mp hy).2]
      rfl
    rw [this, Finset.sum_const, smul_eq_mul, hcard]
  · -- the nodes above `T_min`, window by window
    set Yh := Y.filter (fun y => ¬ y ≤ F.tmin) with hYh
    have hwin : ∀ y ∈ Yh, ∃ w ∈ F.windowEnds, w.1 < y ∧ y ≤ w.2 := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact F.exists_window_of_between htmin hT (not_le.mp hy2) ((hY y).mp hy1).2.2.1
    have key := sort_map_windows (↑Yh : Set ℚ)
      (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ)) F.windowEnds F.windowEnds_pairwise
      (fun w _ => (Finset.finite_toSet Yh).subset Set.inter_subset_left)
      (fun w hw y hy => by
        show ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ) = ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ)
        rw [F.profile_eq_of_mem_windowEnds hw hy.1 hy.2,
          F.profile_eq_of_mem_windowEnds hw (NodeFamily.mem_windowEnds hw).1 le_rfl])
      Yh (fun y => by
        constructor
        · intro hy
          obtain ⟨w, hw, h1, h2⟩ := hwin y hy
          exact ⟨w, hw, Finset.mem_coe.mpr hy, h1, h2⟩
        · rintro ⟨w, hw, hy, -⟩
          exact Finset.mem_coe.mp hy)
    have hsumS : (((Yh.sort (· ≤ ·)).map
        (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ))).sum) =
        (((∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ)) : ℤ) := by
      rw [(List.Perm.map _ (Finset.sort_perm_toList Yh (· ≤ ·))).sum_eq]
      have := Finset.sum_map_toList Yh (fun y => ((F.J + 1 - (F.profile y).toNat : ℕ) : ℤ))
      rw [this]; push_cast; rfl
    rw [key, flatMap_replicate_sum] at hsumS
    have hu : ∀ w ∈ F.windowEnds,
        (((if (0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) ∨ ¬ (w.2 ≤ T) then 0
          else classCount F.reflection b x w.1 w.2 * (F.J + 1 - (F.zprof w.2).toNat) : ℕ)) : ℤ) ≤
        ((Set.ncard ((↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2) : ℕ) : ℤ) *
          ((F.J + 1 - (F.profile w.2).toNat : ℕ) : ℤ) := by
      intro w hw
      have hw1 := (NodeFamily.mem_windowEnds hw).1
      have hw1t := (NodeFamily.mem_windowEnds hw).2.1
      by_cases hP : 0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2
      · rw [if_pos (Or.inl hP)]
        simp only [Nat.cast_zero]; positivity
      · by_cases hle : w.2 ≤ T
        · rw [if_neg (by tauto)]
          have hsub : Cls F.reflection b x ∩ Set.Ioc w.1 w.2 ⊆ (↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2 := by
            intro y hy
            obtain ⟨hyc, hy1, hy2⟩ := hy
            have hpos : 0 < y := lt_of_le_of_lt (le_trans h0 (F.tmin_le hw1t)) hy1
            have hne : y ≠ y0 := by
              rintro rfl
              apply hP
              refine ⟨?_, ?_⟩
              · rw [← F.pprof_eq_of_mem_windowEnds hw hy1 hy2]; exact hy0p
              · show 0 < (Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard
                rw [Set.ncard_pos (finite_Cls_inter_Ioc hx F.reflection b w.1 w.2)]
                exact ⟨y, hyc, hy1, hy2⟩
            refine ⟨?_, hy1, hy2⟩
            rw [Finset.mem_coe, hYh, Finset.mem_filter, hY]
            exact ⟨⟨hyc, hne, le_trans hy2 hle, hpos⟩,
              not_le.mpr (lt_of_le_of_lt (F.tmin_le hw1t) hy1)⟩
          have hnc : classCount F.reflection b x w.1 w.2 ≤
              Set.ncard ((↑Yh : Set ℚ) ∩ Set.Ioc w.1 w.2) :=
            Set.ncard_le_ncard hsub ((Finset.finite_toSet Yh).subset Set.inter_subset_left)
          by_cases h0' : classCount F.reflection b x w.1 w.2 = 0
          · rw [h0', zero_mul, Nat.cast_zero]; positivity
          · have hcpos : 0 < classCount F.reflection b x w.1 w.2 := Nat.pos_of_ne_zero h0'
            have hpp : F.pprof w.2 = 0 := by
              have := F.pprof_nonneg w.2
              by_contra hne
              exact hP ⟨lt_of_le_of_ne this (Ne.symm hne), hcpos⟩
            have hprof : (F.profile w.2).toNat = (F.zprof w.2).toNat := by
              unfold NodeFamily.profile; rw [hpp]; simp
            rw [hprof]
            exact_mod_cast Nat.mul_le_mul_right _ hnc
        · rw [if_pos (Or.inr hle)]
          simp only [Nat.cast_zero]; positivity
    have hL : sumRefl F.J T (F.datumAt n x b).wins ≤
        (∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ) := by
      have hwins : (F.datumAt n x b).wins = F.windowEnds.map (fun w => F.win n x b w.1 w.2) := rfl
      rw [hwins, ← sumRefl_map F.J T F.windowEnds (fun w => F.win n x b w.1 w.2)
        (fun w => if (0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) ∨ ¬ (w.2 ≤ T) then 0
          else classCount F.reflection b x w.1 w.2 * (F.J + 1 - (F.zprof w.2).toNat))
        (fun w _ => rfl)]
      have h2 : ((((F.windowEnds.map (fun w => if (0 < F.pprof w.2 ∧
            0 < classCount F.reflection b x w.1 w.2) ∨
            ¬ (w.2 ≤ T) then 0 else classCount F.reflection b x w.1 w.2 *
              (F.J + 1 - (F.zprof w.2).toNat))).sum : ℕ)) : ℤ) ≤
          (((∑ y ∈ Yh, (F.J + 1 - (F.profile y).toNat) : ℕ)) : ℤ) := by
        rw [← hsumS, Nat.cast_list_sum, List.map_map]
        exact List.sum_le_sum fun w hw => hu w hw
      exact_mod_cast h2
    exact hL
end NodeSum

/-! ### The cap of the class against the datum -/

section Final

open Classical in
/-- **The cap of the reflected class** `r` of `Conf.ofFamilyRefl F n`: at the pole `a` of the x-class,
`min(L, cap_window(a) + cap_window(−a))`; `0` if the class has no pole. -/
noncomputable def capReflFam (F : NodeFamily) (n p : ℕ) (r : ℤ) : ℕ :=
  if h : ∃ a ∈ (Conf.ofFamilyRefl F n).cls p r, (Conf.ofFamilyRefl F n).ord a < 0 then
    capReflConf (Conf.ofFamilyRefl F n) F.J p h.choose
  else 0

lemma dvd_of_cls {conf : Conf} {p : ℕ} {r a : ℤ} (ha : a ∈ conf.cls p r) : (p : ℤ) ∣ a - r :=
  Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Conf.mem_cls.mp ha).2)

/-- **The cap of the class matrix is at most the cap read from `δ(C)`** (equal when the poles lie left of the
start).  Hypotheses: the family is reflected, the class is generic (`p ∤ 2r`), the family has a start and the
datum has one pole slot. -/
theorem capRefl_pole (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) {A0 : ℚ} (hA : F.start = some A0)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) {a : ℤ}
    (ha : a ∈ (Conf.ofFamilyRefl F n).cls p r) (hord : (Conf.ofFamilyRefl F n).ord a < 0) :
    capReflConf (Conf.ofFamilyRefl F n) F.J p a ≤ capNRefl F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) ∧
      capNRefl F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) ≤ (Conf.ofFamilyRefl F n).poleOrd a ∧
      (0 ≤ F.tmin → (∀ y ∈ F.poleSupport, y ≤ A0) →
        capNRefl F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) =
          capReflConf (Conf.ofFamilyRefl F n) F.J p a) := by
  classical
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hx : (0 : ℚ) < (p : ℚ) / n := by
    have : (0 : ℚ) < p := by exact_mod_cast hp
    positivity
  set x : ℚ := (p : ℚ) / n with hxdef
  set b : ℚ := rep F.reflection x ((r : ℚ) / n) with hb
  have hdat : F.datum n x ((r : ℚ) / n) = F.datumAt n x b := rfl
  have hr1 : ¬ (p : ℤ) ∣ r := fun h => hr (dvd_mul_of_dvd_right h 2)
  have hpa : (p : ℤ) ∣ a - r := dvd_of_cls ha
  have ha0 : a ≠ 0 := by
    rintro h0
    apply hr1
    rw [h0] at hpa
    simpa using hpa
  have hna : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    apply hr
    have := dvd_sub h (dvd_mul_of_dvd_right hpa 2)
    have e : 2 * a - 2 * (a - r) = 2 * r := by ring
    rwa [e] at this
  set y0 : ℚ := ((|a| : ℤ) : ℚ) / n with hy0def
  have hy0cls : y0 ∈ Cls F.reflection b x := abs_mem_Cls F hF hn hp r a hpa
  have hprof : F.profile y0 = (Conf.ofFamilyRefl F n).ord a :=
    (Conf.ord_ofFamilyRefl_of_ne F n ha0).symm
  have hy0pole : 0 < F.pprof y0 := by
    have h1 := F.zprof_nonneg y0
    unfold NodeFamily.profile at hprof
    omega
  have hy0supp : y0 ∈ F.support := by
    by_contra hns
    have := profile_eq_zero_of_notMem F hns
    omega
  have huniq : ∀ y y' : ℚ, y ∈ Cls F.reflection b x → y' ∈ Cls F.reflection b x → 0 < F.pprof y →
      0 < F.pprof y' → y = y' :=
    fun y y' hy hy' h1 h2 => pole_node_unique_refl F hF hn hp r hslots hy hy' h1 h2
  obtain ⟨wS, hwS, hw1, hw2⟩ := F.exists_window_of_mem_support hy0supp
  obtain ⟨s, t, hws⟩ := List.append_of_mem hwS
  have hpw : (s ++ wS :: t).Pairwise (fun w w' : ℚ × ℚ => w.2 ≤ w'.1) := by
    rw [← hws]; exact F.windowEnds_pairwise
  obtain ⟨hps, hpm, hpsm⟩ := List.pairwise_append.mp hpw
  have hs_lt : ∀ w ∈ s, w.2 < y0 := fun w hw =>
    lt_of_le_of_lt (hpsm w hw wS (by simp)) hw1
  have ht_ge : ∀ w ∈ t, y0 ≤ w.1 := fun w hw =>
    le_trans hw2 ((List.pairwise_cons.mp hpm).1 w hw)
  have hnohit : ∀ w ∈ F.windowEnds, w ≠ wS →
      ¬(0 < F.pprof w.2 ∧ 0 < classCount F.reflection b x w.1 w.2) := by
    intro w hw hne ⟨hp1, hc1⟩
    have hcnt : 0 < (Cls F.reflection b x ∩ Set.Ioc w.1 w.2).ncard := hc1
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero hcnt.ne'
    obtain ⟨hycls, hy1, hy2⟩ := hy
    have hpy : 0 < F.pprof y := by rw [F.pprof_eq_of_mem_windowEnds hw hy1 hy2]; exact hp1
    have hyy := huniq y y0 hycls hy0cls hpy hy0pole
    subst hyy
    rw [hws] at hw
    rcases List.mem_append.mp hw with h | h
    · exact absurd hy2 (not_le.mpr (hs_lt w h))
    · rcases List.mem_cons.mp h with h | h
      · exact hne h
      · exact absurd hy1 (not_lt.mpr (ht_ge w h))
  have hcntS : 0 < classCount F.reflection b x wS.1 wS.2 := by
    show 0 < (Cls F.reflection b x ∩ Set.Ioc wS.1 wS.2).ncard
    rw [Set.ncard_pos (finite_Cls_inter_Ioc hx F.reflection b wS.1 wS.2)]
    exact ⟨y0, hy0cls, hw1, hw2⟩
  have hhitS : 0 < F.pprof wS.2 ∧ 0 < classCount F.reflection b x wS.1 wS.2 := by
    refine ⟨?_, hcntS⟩
    rw [← F.pprof_eq_of_mem_windowEnds hwS hw1 hw2]; exact hy0pole
  have hwins : (F.datumAt n x b).wins = F.windowEnds.map (fun w => F.win n x b w.1 w.2) := rfl
  have hwins' : (F.datumAt n x b).wins =
      s.map (fun w => F.win n x b w.1 w.2) ++ F.win n x b wS.1 wS.2 ::
        t.map (fun w => F.win n x b w.1 w.2) := by
    rw [hwins, hws]; simp
  have hnoS : ∀ w ∈ s.map (fun w => F.win n x b w.1 w.2), ¬(0 < w.pole ∧ 0 < w.cnt) := by
    intro w hw
    obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
    refine hnohit w0 (by rw [hws]; simp [hw0]) (fun h => ?_)
    have h3 := hpsm w0 hw0 wS (by simp)
    rw [h] at h3
    exact absurd (NodeFamily.mem_windowEnds hwS).1 (not_lt.mpr h3)
  have hhit : hitNet (F.datumAt n x b).wins = some (F.zprof wS.2 - F.pprof wS.2) := by
    rw [hwins']
    exact hitNet_append hnoS hhitS
  have hhitHi : hitHi (F.datumAt n x b).wins = some wS.2 := by
    rw [hwins']
    exact hitHi_append hnoS hhitS
  have hprofS : F.profile y0 = F.zprof wS.2 - F.pprof wS.2 :=
    F.profile_eq_of_mem_windowEnds hwS hw1 hw2
  have he : F.zprof wS.2 - F.pprof wS.2 < 0 := by rw [← hprofS, hprof]; exact hord
  have hpo : (Conf.ofFamilyRefl F n).poleOrd a = (-(F.zprof wS.2 - F.pprof wS.2)).toNat := by
    unfold Conf.poleOrd; rw [← hprofS, hprof]
  have hA0t := A0_mem_thresholdSet F hA
  have hwt := (NodeFamily.mem_windowEnds hwS).2.2.1
  have hT : max A0 wS.2 ∈ F.thresholdSet := by
    rcases le_total A0 wS.2 with h | h
    · rw [max_eq_right h]; exact hwt
    · rw [max_eq_left h]; exact hA0t
  have hinj : Function.Injective (fun j : ℤ => (j : ℚ) / n) := by
    intro j j' h
    have := (div_left_inj' hn'.ne').mp h
    exact_mod_cast this
  rw [hdat]
  unfold capNRefl
  rw [hA, hhit, hhitHi]
  dsimp only
  rw [if_pos he]
  have hfirst : capReflConf (Conf.ofFamilyRefl F n) F.J p a ≤ min (-(F.zprof wS.2 - F.pprof wS.2)).toNat
      ((F.datumAt n x b).lowCnt * (F.J + 1) + sumRefl F.J (max A0 wS.2) (F.datumAt n x b).wins) := by
    unfold capReflConf
    refine le_min ((min_le_left _ _).trans (le_of_eq hpo)) ((min_le_right _ _).trans ?_)
    refine (capWin_pair_le F hn F.J a hna).trans ?_
    rw [← Finset.sum_image (f := fun y : ℚ => F.J + 1 - (F.profile y).toNat)
      (g := fun j : ℤ => (j : ℚ) / n) (fun i _ j _ h => hinj h)]
    refine nodes_sum_le F hF hx n b hT y0 huniq hy0cls hy0pole _ ?_
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨hj1, hj2⟩, hjd, hjne⟩ := mem_reflNodes.mp hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Cls_datum_iff F hF hx n r]
      rcases hjd with hjd | hjd
      · left
        refine (mem_Cls1_div_iff hn hp r j).mpr ?_
        have := dvd_add hjd hpa
        rwa [sub_add_sub_cancel] at this
      · right
        refine (mem_Cls1_div_iff hn hp (-r) j).mpr ?_
        have := dvd_sub hjd hpa
        have e : j + a - (a - r) = j - -r := by ring
        rwa [e] at this
    · intro h
      exact hjne (hinj h)
    · by_cases h1 : j ≤ F.k0 n - 1
      · have hk : F.k0 n - 1 = ⌊(n : ℚ) * A0⌋ := by unfold NodeFamily.k0; rw [hA]; ring
        have : (j : ℚ) ≤ (n : ℚ) * A0 := by
          have h2 : (j : ℚ) ≤ ((⌊(n : ℚ) * A0⌋ : ℤ) : ℚ) := by exact_mod_cast (hk ▸ h1)
          exact h2.trans (Int.floor_le _)
        have : (j : ℚ) / n ≤ A0 := by rw [div_le_iff₀ hn']; linarith
        exact this.trans (le_max_left _ _)
      · have h2 : j ≤ |a| := by
          by_contra hh
          have := le_max_iff.mp (show j ≤ max (F.k0 n - 1) |a| from hj2)
          omega
        have : (j : ℚ) / n ≤ y0 := by
          rw [hy0def]; exact div_le_div_of_nonneg_right (by exact_mod_cast h2) hn'.le
        exact (this.trans hw2).trans (le_max_right _ _)
    · have : (0 : ℚ) < j := by exact_mod_cast hj1
      positivity
  refine ⟨hfirst, (min_le_left _ _).trans (le_of_eq hpo.symm), ?_⟩
  intro h0 hRS
  have hy0A : y0 ≤ A0 := hRS y0 (F.mem_poleSupport_of_profile_neg (by rw [hprof]; exact hord))
  have hwA : wS.2 ≤ A0 := by
    by_contra hlt
    exact (NodeFamily.mem_windowEnds hwS).2.2.2 A0 hA0t ⟨lt_of_lt_of_le hw1 hy0A, not_le.mp hlt⟩
  have hTA : max A0 wS.2 = A0 := max_eq_left hwA
  have hK : |a| ≤ F.k0 n - 1 := by
    have hk : F.k0 n - 1 = ⌊(n : ℚ) * A0⌋ := by unfold NodeFamily.k0; rw [hA]; ring
    rw [hk]
    refine Int.le_floor.mpr ?_
    have : ((|a| : ℤ) : ℚ) / n ≤ A0 := hy0A
    rw [div_le_iff₀ hn', mul_comm] at this
    exact_mod_cast this
  have hXS : (F.datumAt n x b).lowCnt * (F.J + 1) + sumRefl F.J A0 (F.datumAt n x b).wins ≤
      capWin (Conf.ofFamilyRefl F n) F.J p a + capWin (Conf.ofFamilyRefl F n) F.J p (-a) := by
    rw [capWin_pair_eq F hn F.J a hna hK,
      ← Finset.sum_image (f := fun y : ℚ => F.J + 1 - (F.profile y).toNat)
        (g := fun j : ℤ => (j : ℚ) / n) (fun i _ j _ h => hinj h)]
    refine nodes_sum_ge F hF hx n b hA0t h0 y0 huniq hy0cls hy0pole _ ?_
    intro y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨⟨hj1, hj2⟩, hjd, hjne⟩ := mem_reflNodes.mp hj
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Cls_datum_iff F hF hx n r]
        rcases hjd with hjd | hjd
        · left
          refine (mem_Cls1_div_iff hn hp r j).mpr ?_
          have := dvd_add hjd hpa
          rwa [sub_add_sub_cancel] at this
        · right
          refine (mem_Cls1_div_iff hn hp (-r) j).mpr ?_
          have := dvd_sub hjd hpa
          have e : j + a - (a - r) = j - -r := by ring
          rwa [e] at this
      · intro h
        exact hjne (hinj h)
      · have hk : F.k0 n - 1 = ⌊(n : ℚ) * A0⌋ := by unfold NodeFamily.k0; rw [hA]; ring
        have : (j : ℚ) ≤ (n : ℚ) * A0 := by
          have h2 : (j : ℚ) ≤ ((⌊(n : ℚ) * A0⌋ : ℤ) : ℚ) := by exact_mod_cast (hk ▸ hj2)
          exact h2.trans (Int.floor_le _)
        rw [div_le_iff₀ hn']; linarith
      · have : (0 : ℚ) < j := by exact_mod_cast hj1
        positivity
    · rintro ⟨hyc, hyne, hyA, hypos⟩
      rw [Cls_datum_iff F hF hx n r] at hyc
      obtain ⟨j, rfl, hjd⟩ : ∃ j : ℤ, y = (j : ℚ) / n ∧
          ((p : ℤ) ∣ j - a ∨ (p : ℤ) ∣ j + a) := by
        rcases hyc with hc | hc
        · obtain ⟨j, hyj, hjd⟩ := node_cast r hc
          refine ⟨j, hyj, Or.inl ?_⟩
          have := dvd_sub hjd hpa
          have e : j - r - (a - r) = j - a := by ring
          rwa [e] at this
        · obtain ⟨j, hyj, hjd⟩ := node_cast (-r) hc
          refine ⟨j, hyj, Or.inr ?_⟩
          have := dvd_add hjd hpa
          have e : j - -r + (a - r) = j + a := by ring
          rwa [e] at this
      refine Finset.mem_image.mpr ⟨j, mem_reflNodes.mpr ⟨⟨?_, ?_⟩, hjd, ?_⟩, rfl⟩
      · have : (0 : ℚ) < j := by
          have := mul_pos hypos hn'
          rwa [div_mul_cancel₀ _ hn'.ne'] at this
        exact_mod_cast this
      · have hk : F.k0 n - 1 = ⌊(n : ℚ) * A0⌋ := by unfold NodeFamily.k0; rw [hA]; ring
        rw [hk]
        refine Int.le_floor.mpr ?_
        rw [div_le_iff₀ hn', mul_comm] at hyA
        exact_mod_cast hyA
      · intro hj
        exact hyne (by rw [hj])
  rw [hTA]
  rw [← hpo]
  rw [hTA, ← hpo] at hfirst
  exact le_antisymm (min_le_min le_rfl hXS) hfirst

theorem capReflFam_le (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r) {A0 : ℚ} (hA : F.start = some A0)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) :
    capReflFam F n p r ≤ capNRefl F (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)) := by
  unfold capReflFam
  split_ifs with hex
  · exact (capRefl_pole F hF hn hp r hr hA hslots hex.choose_spec.1 hex.choose_spec.2).1
  · exact Nat.zero_le _

/-- Two poles of the x-class `r` coincide when the datum has one pole slot. -/
theorem refl_pole_unique (F : NodeFamily) (hF : F.reflection = true) {n p : ℕ} (hn : 0 < n)
    (hp : 0 < p) (r : ℤ) (hr : ¬ (p : ℤ) ∣ 2 * r)
    (hslots : (F.datum n ((p : ℚ) / n) ((r : ℚ) / n)).poleSlots = 1) {a b : ℤ}
    (ha : a ∈ (Conf.ofFamilyRefl F n).cls p r) (hoa : (Conf.ofFamilyRefl F n).ord a < 0)
    (hb : b ∈ (Conf.ofFamilyRefl F n).cls p r) (hob : (Conf.ofFamilyRefl F n).ord b < 0) : a = b := by
  have hr1 : ¬ (p : ℤ) ∣ r := fun h => hr (dvd_mul_of_dvd_right h 2)
  have hnz : ∀ c : ℤ, (p : ℤ) ∣ c - r → c ≠ 0 := by
    intro c hc h0
    apply hr1
    rw [h0] at hc
    simpa using hc
  have hpole : ∀ c : ℤ, c ∈ (Conf.ofFamilyRefl F n).cls p r → (Conf.ofFamilyRefl F n).ord c < 0 →
      0 < F.pprof (((|c| : ℤ) : ℚ) / n) := by
    intro c hc hoc
    have hc0 := hnz c (dvd_of_cls hc)
    have h1 := F.zprof_nonneg (((|c| : ℤ) : ℚ) / n)
    have h2 := Conf.ord_ofFamilyRefl_of_ne F n hc0
    unfold NodeFamily.profile at h2
    omega
  have hy := pole_node_unique_refl F hF hn hp r hslots (abs_mem_Cls F hF hn hp r a (dvd_of_cls ha))
    (abs_mem_Cls F hF hn hp r b (dvd_of_cls hb)) (hpole a ha hoa) (hpole b hb hob)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have habs : |a| = |b| := by
    have := (div_left_inj' hn0).mp hy
    exact_mod_cast this
  rcases abs_eq_abs.mp habs with h | h
  · exact h
  · exfalso
    apply hr
    have h1 := dvd_of_cls ha
    have h2 := dvd_of_cls hb
    rw [h] at h1
    have h3 := dvd_sub h1 h2
    have e : -b - r - (b - r) = -(2 * b) := by ring
    rw [e, dvd_neg] at h3
    have h4 := dvd_sub (dvd_mul_of_dvd_right h2 2) h3
    have e2 : 2 * (b - r) - 2 * b = -(2 * r) := by ring
    rw [e2, dvd_neg] at h4
    exact h4

end Final

end CatalanCore.Uniform.Content.Generic.UR
