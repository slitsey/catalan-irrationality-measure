module

public import CatalanCore.Uniform.Content.Generic.UR.ArmClassCutCoordinates
public import CatalanCore.Uniform.Content.Generic.UR.ArmCutGroupsRead
public import CatalanCore.Uniform.Content.Generic.UR.ArmLiveIndexRead

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset HOL

private def armClassCutForms (a : LownerArmClass) : List Form :=
  lownerBottomForm :: lownerTopForm :: a.cuts.flatMap fun s =>
    (s.liveFloors a.lowerEnd a.upperEnd).map s.cut

private def armCutIntersection (f g : Form) : ℚ :=
  (g.u - f.u) / (f.v - g.v)

/-- The finite rational positions where the source floors or their folded
order can change within this class. -/
def armClassCutTieSites (a : LownerArmClass) : Finset ℚ :=
  ((armClassCutForms a).flatMap fun f => (armClassCutForms a).map (armCutIntersection f)).toFinset

/-- A reduced prime-to-rank ratio cannot equal any of a finite set of
fixed rational positions once the prime exceeds their numerators. -/
theorem armPrime_avoids_fixed_sites (S : Finset ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n p : ℕ}, 0 < n → p.Prime → ¬ p ∣ n →
      L * n < p ^ 2 → (p : ℚ) / n ∉ S := by
  let H := max 1 (S.sup fun q => q.num.natAbs)
  refine ⟨H ^ 2, by dsimp [H]; positivity, ?_⟩
  intro n p hn hp hND hCut hMem
  let q : ℚ := (p : ℚ) / n
  have hH : H < p := by
    by_contra! hh
    exact ((Nat.le_mul_of_pos_right _ hn).trans_lt hCut).not_ge (Nat.pow_le_pow_left hh 2)
  have hB : q.num.natAbs ≤ H :=
    (Finset.le_sup (s := S) (f := fun r : ℚ => r.num.natAbs) hMem).trans (le_max_right _ _)
  have hq : 0 < q := div_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hPos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt ((Rat.num_pos).mpr hq))
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdQ : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hEq : (p : ℚ) * q.den = (q.num : ℚ) * n :=
    (div_eq_div_iff hnQ hdQ).mp q.num_div_den.symm
  have hz : (p : ℤ) * (q.den : ℤ) = q.num * (n : ℤ) := by exact_mod_cast hEq
  have hNat : p * q.den = q.num.natAbs * n := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz
  have hD : p ∣ q.num.natAbs * n := hNat ▸ dvd_mul_right p q.den
  have hd := ((hp.prime.dvd_mul).mp hD).resolve_right hND
  exact (hB.trans_lt hH).not_ge (Nat.le_of_dvd hPos hd)

private theorem armCut_ne_of_sites (a : LownerArmClass) (x : ℚ)
    (h : x ∉ armClassCutTieSites a) {f g : Form}
    (hf : f ∈ armClassCutForms a) (hg : g ∈ armClassCutForms a) (hne : f ≠ g) :
    f.eval x ≠ g.eval x := by
  intro he
  by_cases hs : f.v = g.v
  · have ht : f.u = g.u := by
      unfold Form.eval at he
      rw [hs] at he
      exact add_right_cancel he
    apply hne
    cases f
    cases g
    simp_all
  · apply h
    have hx : x = armCutIntersection f g := by
      apply (eq_div_iff (sub_ne_zero.mpr hs)).mpr
      unfold Form.eval at he
      linarith only [he, mul_sub x f.v g.v, mul_comm x f.v, mul_comm x g.v]
    rw [hx]
    change armCutIntersection f g ∈ ((armClassCutForms a).flatMap fun f =>
      (armClassCutForms a).map (armCutIntersection f)).toFinset
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

private theorem armInputCut_mem (a : LownerArmClass) (x : ℚ)
    (hlo : 0 < a.lowerEnd) (hx : a.lowerEnd < x ∧ x < a.upperEnd)
    (s : LownerCutSource) (hs : s ∈ a.cuts) :
    s.cut ⌊s.slope + s.intercept / x⌋ ∈ armClassCutForms a := by
  have h := (s.mem_liveFloors hlo (hx.1.trans hx.2) ⌊s.slope + s.intercept / x⌋).mpr
    ⟨x, hx.1, hx.2, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨_, h, rfl⟩⟩))

private theorem armInputCut_zip (sources : List LownerCutSource) (x : ℚ) :
    (sources.zip (sources.map (fun s => ⌊s.slope + s.intercept / x⌋))).map
      (fun (s, k) => (s.label, s.cut k)) =
    sources.map (fun s => (s.label, s.cut ⌊s.slope + s.intercept / x⌋)) := by
  induction sources with
  | nil => rfl
  | cons s sources ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- The pointwise folded data used by the actual counted index. -/
structure ArmClassCutRead (a : LownerArmClass) (x : ℚ) (i : LownerFormulaIndex) : Prop where
  live : i ∈ lownerLiveIndices a.lowerEnd a.upperEnd a.cuts []
  atPoint : i.band.Contains x
  floors : i.floors = a.cuts.map (fun s => ⌊s.slope + s.intercept / x⌋)
  bottom : i.groups.bottom.form = lownerBottomForm
  top : i.groups.top.form = lownerTopForm
  ordered : (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Pairwise
    (fun f g => f.form.eval x < g.form.eval x)
  labels : ∀ s ∈ a.cuts, ∀ f : Form,
    (∃ g ∈ i.groups.bottom :: (i.groups.interior ++ [i.groups.top]),
      g.form = f ∧ s.label ∈ g.labels) ↔ f = s.cut ⌊s.slope + s.intercept / x⌋

/-- Every point inside the class away from its fixed rational ties has an
actual live index with exactly the folded cut coordinates and labels. -/
theorem armClassCutRead_at (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hM : M.Covers D.shifts) :
    let a := lownerArmClass D M u
    a.lowerEnd < x → x < a.upperEnd → x ∉ armClassCutTieSites a →
      ∃ i, ArmClassCutRead a x i := by
  dsimp only
  intro hL hU hSites
  let a := lownerArmClass D M u
  let floors := a.cuts.map (fun s => ⌊s.slope + s.intercept / x⌋)
  let cuts := (a.cuts.zip floors).map (fun (s, k) => (s.label, s.cut k))
  let groups := lownerGroupCuts cuts
  have hLo := (armModeClass_domain D M u hM).1
  have hx := hLo.trans hL
  have hInput (s : LownerCutSource) (hs : s ∈ a.cuts) :
      s.cut ⌊s.slope + s.intercept / x⌋ ∈ armClassCutForms a :=
    armInputCut_mem a x hLo ⟨hL, hU⟩ s hs
  have hBot : lownerBottomForm ∈ armClassCutForms a := List.mem_cons_self
  have hAway (s : LownerCutSource) (hs : s ∈ a.cuts) :
      s.intercept = 0 ∨ (⌊s.slope + s.intercept / x⌋ : ℚ) < s.slope + s.intercept / x := by
    by_cases hI : s.intercept = 0
    · exact Or.inl hI
    right
    let f := s.cut ⌊s.slope + s.intercept / x⌋
    have hn : f ≠ lownerBottomForm := fun he => hI (congrArg Form.u he)
    have hne := armCut_ne_of_sites a x hSites (hInput s hs) hBot hn
    have h := Int.floor_le (s.slope + s.intercept / x)
    apply lt_of_le_of_ne h
    intro he
    apply hne
    have hz : s.slope + s.intercept / x - (⌊s.slope + s.intercept / x⌋ : ℤ) = 0 :=
      sub_eq_zero.mpr he.symm
    rw [armCut_eval_fraction s x hx, hz, zero_mul]
    simp [lownerBottomForm, Form.eval]
  have hSource (f : LownerCutGroup) (hf : f ∈ groups.interior) :
      ∃ s ∈ a.cuts, f.form = s.cut ⌊s.slope + s.intercept / x⌋ := by
    obtain ⟨⟨l, hl⟩, _⟩ := armCutGroups_interior_form cuts f hf
    change (l, f.form) ∈ (a.cuts.zip (a.cuts.map _)).map _ at hl
    rw [armInputCut_zip] at hl
    obtain ⟨s, hs, he⟩ := List.mem_map.mp hl
    exact ⟨s, hs, (Prod.mk.inj he).2.symm⟩
  have hPair : groups.interior.Pairwise (fun f g => f.form ≠ g.form) := by
    have h := armCutGroups_interior_nodup cuts
    rw [List.Nodup, List.pairwise_map] at h
    exact h
  have hDistinct : groups.interior.Pairwise (fun f g => f.form.eval x ≠ g.form.eval x) := by
    apply List.Pairwise.imp_of_mem _ hPair
    intro f g hf hg hne
    obtain ⟨sf, hsf, heF⟩ := hSource f hf
    obtain ⟨sg, hsg, heG⟩ := hSource g hg
    have hF : f.form ∈ armClassCutForms a := by rw [heF]; exact hInput sf hsf
    have hG : g.form ∈ armClassCutForms a := by rw [heG]; exact hInput sg hsg
    exact armCut_ne_of_sites a x hSites hF hG hne
  obtain ⟨i, hi, hat, hFloor, hBottom, hTop, hPerm, hSorted⟩ :=
    armLiveSimpleIndex_at a.lowerEnd a.upperEnd x a.cuts hLo ⟨hL, hU⟩ hAway hDistinct
  have hFullPerm : (i.groups.bottom :: (i.groups.interior ++ [i.groups.top])).Perm
      (groups.bottom :: (groups.interior ++ [groups.top])) := by
    rw [hBottom, hTop]
    exact (hPerm.append_right _).cons _
  have hB : i.groups.bottom.form = lownerBottomForm := by
    rw [hBottom]
    rw [lownerGroupCuts]
  have hT : i.groups.top.form = lownerTopForm := by
    rw [hTop]
    rw [lownerGroupCuts]
  have hb : i.groups.bottom.form.eval x = 0 := by simp [hB, lownerBottomForm, Form.eval]
  have ht : i.groups.top.form.eval x = x := by simp [hT, lownerTopForm, Form.eval]
  have hRange (f : LownerCutGroup) (hf : f ∈ i.groups.interior) :
      0 < f.form.eval x ∧ f.form.eval x < x := by
    have hf' := hPerm.mem_iff.mp hf
    obtain ⟨s, hs, he⟩ := hSource f hf'
    have hn := (armCutGroups_interior_form cuts f hf').2.1
    have hmem : f.form ∈ armClassCutForms a := by rw [he]; exact hInput s hs
    have hne := armCut_ne_of_sites a x hSites hmem hBot hn
    have hz : f.form.eval x ≠ 0 := by simpa [lownerBottomForm, Form.eval] using hne
    have hLower := Int.floor_le (s.slope + s.intercept / x)
    have hUpper := Int.lt_floor_add_one (s.slope + s.intercept / x)
    have hr : 0 ≤ f.form.eval x ∧ f.form.eval x < x := by
      rw [he, armCut_eval_fraction s x hx]
      have hh : s.slope + s.intercept / x - (⌊s.slope + s.intercept / x⌋ : ℤ) < 1 :=
        sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using hUpper)
      exact ⟨mul_nonneg (sub_nonneg.mpr hLower) hx.le,
        (mul_lt_mul_of_pos_right hh hx).trans_eq (one_mul x)⟩
    exact ⟨lt_of_le_of_ne hr.1 hz.symm, hr.2⟩
  refine ⟨i, hi, hat, hFloor, hB, hT, ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, hSorted, by simp, ?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · simpa only [hb] using (hRange f hf).1
      · rcases List.mem_singleton.mp hf with rfl
        simpa only [hb, ht] using hx
    · intro f hf g hg
      rcases List.mem_singleton.mp hg with rfl
      simpa only [ht] using (hRange f hf).2
  · intro s hs f
    have hLabel : (s.label, f) ∈ cuts ↔ f = s.cut ⌊s.slope + s.intercept / x⌋ := by
      change (s.label, f) ∈ (a.cuts.zip (a.cuts.map _)).map _ ↔ _
      rw [armInputCut_zip]
      constructor
      · intro hm
        obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
        obtain ⟨hID, hForm⟩ := Prod.mk.inj he
        have hQ := armClass_cut_get D M u q hq
        rw [hID, armClass_cut_get D M u s hs] at hQ
        obtain rfl := Option.some.inj hQ
        exact hForm.symm
      · rintro rfl
        exact List.mem_map.mpr ⟨s, hs, rfl⟩
    have hGroup := armCutGroups_label cuts s.label f
    dsimp only at hGroup
    rw [← hLabel, hGroup]
    exact ⟨fun ⟨g, hg, h⟩ => ⟨g, hFullPerm.mem_iff.mp hg, h⟩,
      fun ⟨g, hg, h⟩ => ⟨g, hFullPerm.mem_iff.mpr hg, h⟩⟩

#print axioms armClassCutRead_at
#print axioms armPrime_avoids_fixed_sites

end CatalanCore.Uniform.Content.Generic.UR
