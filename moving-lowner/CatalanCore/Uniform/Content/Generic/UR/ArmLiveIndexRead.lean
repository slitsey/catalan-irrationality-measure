module

public import CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaIndex
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaFloorSound
import all CatalanCore.Uniform.Content.Generic.UR.LownerFormulaLiveSupport

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

/-- The rational point lies strictly inside the compiled live band. -/
def LownerIndexBand.Contains (band : LownerIndexBand) (x : ℚ) : Prop :=
  band.interval.lower.toRat < x ∧ x < band.interval.upper.toRat

private theorem armBand_clip_at (band : LownerIndexBand) (hV : band.Valid)
    (x : ℚ) (xs : List RootAtom) :
    (xs.foldl LownerIndexBand.restrict band).Contains x ↔ band.Contains x ∧
      ∀ g ∈ xs, g.toScaledInt.interior (x : ℝ) := by
  unfold LownerIndexBand.Contains
  rw [restrictList_interval]
  simpa only [Set.mem_Ioo, Rat.cast_lt] using
    GuardedDensity.clipFold_mem xs band.interval hV.1 hV.2 (x : ℝ)

private theorem armBand_live (band : LownerIndexBand) (hV : band.Valid) {x : ℚ}
    (h : band.Contains x) : band.interval.live = true :=
  (RootFraction.toRat_lt _ _ hV.1 hV.2).mpr (h.1.trans h.2)

private theorem armFloor_guards_at (s : LownerCutSource) (x : ℚ) (hx : 0 < x)
    (hAway : s.intercept = 0 ∨
      (⌊s.slope + s.intercept / x⌋ : ℚ) < s.slope + s.intercept / x) :
    ∀ g ∈ s.floorGuards ⌊s.slope + s.intercept / x⌋,
      g.toScaledInt.interior (x : ℝ) := by
  let k : ℤ := ⌊s.slope + s.intercept / x⌋
  let f := s.cut k
  have hCut : f.eval x = (s.slope + s.intercept / x - (k : ℚ)) * x :=
    cut_eval_phase s k x hx.ne'
  have hCut₀ : 0 ≤ f.eval x := by
    rw [hCut]
    exact mul_nonneg (sub_nonneg.mpr (Int.floor_le _)) hx.le
  have hCut₁ : f.eval x < x := by
    rw [hCut]
    have hFloor := Int.lt_floor_add_one (s.slope + s.intercept / x)
    exact (mul_lt_mul_of_pos_right (show s.slope + s.intercept / x - (k : ℚ) < 1 by
      linarith only [hFloor]) hx).trans_eq (one_mul x)
  intro g hg
  change g ∈ s.floorGuards k at hg
  simp only [LownerCutSource.floorGuards, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · by_cases h : 0 < f.eval x
    · apply atom_interior_of_evalQ_pos
      simpa [f, RootAtom.evalQ, lownerLessForm, lownerBottomForm, Form.eval, add_comm] using h
    · have he := le_antisymm (le_of_not_gt h) hCut₀
      have hc : s.intercept = 0 := by
        rcases hAway with h | h'
        · exact h
        · exact (h ((hCut.symm) ▸ mul_pos (sub_pos.mpr h') hx)).elim
      have hv : s.slope - (k : ℚ) = 0 := by
        change s.intercept + (s.slope - (k : ℚ)) * x = 0 at he
        rw [hc, zero_add, mul_eq_zero] at he
        exact he.resolve_right hx.ne'
      apply (GuardedDensity.scaledAtom_interior _ (x : ℝ)).mpr
      right
      simp [GuardedDensity.atomInterior, LownerCutSource.cut, lownerLessForm,
        lownerBottomForm, hc, hv]
  · apply atom_interior_of_evalQ_pos
    change 0 < (1 - f.v) * x + (0 - f.u)
    unfold Form.eval at hCut₁
    linarith only [hCut₁, sub_mul (1 : ℚ) f.v x]

private theorem armFloor_run_at (todo : List LownerCutSource)
    (states : List (LownerIndexBand × List ℤ)) (band : LownerIndexBand) (floors : List ℤ)
    (x : ℚ) (hm : (band, floors) ∈ states) (hV : band.Valid)
    (hLo : 0 < band.interval.lower.toRat) (hX : band.Contains x)
    (hAway : ∀ s ∈ todo, s.intercept = 0 ∨
      (⌊s.slope + s.intercept / x⌋ : ℚ) < s.slope + s.intercept / x) :
    ∃ out, (out, (todo.map (fun s => ⌊s.slope + s.intercept / x⌋)).reverse ++ floors) ∈
      todo.foldl (fun states s => states.flatMap (lownerFloorStep s)) states ∧
      out.Valid ∧ 0 < out.interval.lower.toRat ∧ out.Contains x := by
  induction todo generalizing states band floors with
  | nil => exact ⟨band, hm, hV, hLo, hX⟩
  | cons s todo ih =>
    let k := ⌊s.slope + s.intercept / x⌋
    let gs := s.floorGuards k
    let b := gs.foldl LownerIndexBand.restrict band
    have hk : k ∈ s.liveFloors band.interval.lower.toRat band.interval.upper.toRat :=
      (s.mem_liveFloors hLo (hX.1.trans hX.2) k).mpr ⟨x, hX.1, hX.2, rfl⟩
    have hMem : (b, k :: floors) ∈ states.flatMap (lownerFloorStep s) := by
      apply List.mem_flatMap.mpr
      exact ⟨(band, floors), hm, List.mem_map.mpr ⟨k, hk, rfl⟩⟩
    have hx : b.Contains x := (armBand_clip_at band hV x gs).mpr
      ⟨hX, armFloor_guards_at s x (hLo.trans hX.1) (hAway s List.mem_cons_self)⟩
    have hb := restrictList_bounds gs band hV
    have hLow := hLo.trans_le (hb.2 (armBand_live b hb.1 hx)).2.1
    obtain ⟨out, hout, ho⟩ := ih _ b _ hMem hb.1 hLow hx
      (fun t ht => hAway t (List.mem_cons_of_mem _ ht))
    refine ⟨out, ?_, ho⟩
    simpa only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, k] using hout

/-- The exact reciprocal floors occur together in a live floor state at
every positive point that avoids the nonconstant floor ties. -/
private theorem armLiveFloorStates_at (lo hi x : ℚ) (sources : List LownerCutSource)
    (hLo : 0 < lo) (hx : lo < x ∧ x < hi)
    (hAway : ∀ s ∈ sources, s.intercept = 0 ∨
      (⌊s.slope + s.intercept / x⌋ : ℚ) < s.slope + s.intercept / x) :
    ∃ b, (b, (sources.map (fun s => ⌊s.slope + s.intercept / x⌋)).reverse) ∈
      sources.foldl (fun states s => states.flatMap (lownerFloorStep s))
        [(LownerIndexBand.start lo hi, [])] ∧ b.Valid ∧ b.Contains x := by
  let b := LownerIndexBand.start lo hi
  have hlo : b.interval.lower.toRat = lo := Rat.num_divInt_den lo
  have hhi : b.interval.upper.toRat = hi := Rat.num_divInt_den hi
  have hb := guardedClip_bounds lo hi []
  have hV : b.Valid := ⟨hb.1, hb.2.1⟩
  have hX : b.Contains x := by
    unfold LownerIndexBand.Contains
    rwa [hlo, hhi]
  obtain ⟨out, hout, hOk, _, hIn⟩ := armFloor_run_at sources [(b, [])] b [] x
    List.mem_cons_self hV (hlo.symm ▸ hLo) hX hAway
  exact ⟨out, by simpa only [List.append_nil] using hout, hOk, hIn⟩

private theorem armOrder_restrict_at (b : LownerIndexBand) (hV : b.Valid)
    (x : ℚ) (hX : b.Contains x) (a d : Form) (h : a.eval x < d.eval x) :
    let atom := lownerLessForm a d
    (b.restrict atom).Contains x ∧ b.restrict? atom = some (b.restrict atom) := by
  let atom := lownerLessForm a d
  have ha : 0 < atom.evalQ x := by
    simp only [atom, RootAtom.evalQ, lownerLessForm, Form.eval] at h ⊢
    linarith only [h, sub_mul d.v a.v x]
  have hc : (b.restrict atom).Contains x :=
    (armBand_clip_at b hV x [atom]).mpr
      ⟨hX, by simpa using atom_interior_of_evalQ_pos atom x ha⟩
  have hLive : (b.restrict (lownerLessForm a d)).interval.live = true :=
    armBand_live _ (b.valid_restrict hV atom) hc
  exact ⟨hc, by simp [LownerIndexBand.restrict?, hLive]⟩

private theorem armInsert_order_at (g : LownerCutGroup)
    (pre xs : List LownerCutGroup) (b : LownerIndexBand) (x : ℚ)
    (hV : b.Valid) (hX : b.Contains x)
    (hDistinct : ∀ a ∈ xs, g.form.eval x ≠ a.form.eval x)
    (hSorted : xs.Pairwise (fun a d => a.form.eval x < d.form.eval x)) :
    ∃ out rest, (out, pre.reverse ++ rest) ∈ lownerInsertOrder g pre b xs ∧
      out.Valid ∧ out.Contains x ∧ rest.Perm (g :: xs) ∧
      rest.Pairwise (fun a d => a.form.eval x < d.form.eval x) := by
  induction xs generalizing pre b with
  | nil => exact ⟨b, [g], by simp [lownerInsertOrder], hV, hX, List.Perm.refl _, by simp⟩
  | cons a xs ih =>
    rw [List.pairwise_cons] at hSorted
    rcases lt_or_gt_of_ne (hDistinct a List.mem_cons_self) with h | h
    · let atom := lownerLessForm g.form a.form
      obtain ⟨ha, hSome⟩ := armOrder_restrict_at b hV x hX g.form a.form h
      refine ⟨b.restrict atom, g :: a :: xs, ?_, b.valid_restrict hV atom, ha,
        List.Perm.refl _, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hSorted⟩⟩
      · simp only [lownerInsertOrder, List.mem_append]
        left
        simp [hSome, atom]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h
        · exact h.trans (hSorted.1 d hd)
    · let atom := lownerLessForm a.form g.form
      obtain ⟨ha, hSome⟩ := armOrder_restrict_at b hV x hX a.form g.form h
      obtain ⟨out, rest, hm, hOut, hAt, hPerm, hSort⟩ :=
        ih (a :: pre) (b.restrict atom) (b.valid_restrict hV atom) ha
          (fun d hd => hDistinct d (List.mem_cons_of_mem _ hd)) hSorted.2
      refine ⟨out, a :: rest, ?_, hOut, hAt,
        (hPerm.cons a).trans (List.Perm.swap g a xs), List.pairwise_cons.mpr ⟨?_, hSort⟩⟩
      · simp only [lownerInsertOrder, List.mem_append, List.mem_flatMap]
        right
        refine ⟨b.restrict atom, by simp [atom, hSome], ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hm
      · intro d hd
        rcases List.mem_cons.mp (hPerm.mem_iff.mp hd) with rfl | hd
        · exact h
        · exact hSorted.1 d hd

private theorem armOrder_run_at (todo cur : List LownerCutGroup)
    (states : List (LownerIndexBand × List LownerCutGroup)) (b : LownerIndexBand)
    (x : ℚ) (hm : (b, cur) ∈ states) (hV : b.Valid) (hX : b.Contains x)
    (hCross : ∀ a ∈ todo, ∀ d ∈ cur, a.form.eval x ≠ d.form.eval x)
    (hDistinct : todo.Pairwise (fun a d => a.form.eval x ≠ d.form.eval x))
    (hSorted : cur.Pairwise (fun a d => a.form.eval x < d.form.eval x)) :
    ∃ out rest, (out, rest) ∈ todo.foldl (fun states g => states.flatMap (lownerOrderStep g)) states ∧
      out.Valid ∧ out.Contains x ∧ rest.Perm (todo.reverse ++ cur) ∧
      rest.Pairwise (fun a d => a.form.eval x < d.form.eval x) := by
  induction todo generalizing cur states b with
  | nil => exact ⟨b, cur, hm, hV, hX, List.Perm.refl _, hSorted⟩
  | cons g todo ih =>
    rw [List.pairwise_cons] at hDistinct
    obtain ⟨out, next, hMem, hOut, hAt, hPerm, hSort⟩ :=
      armInsert_order_at g [] cur b x hV hX (hCross g List.mem_cons_self) hSorted
    have hStep : (out, next) ∈ states.flatMap (lownerOrderStep g) :=
      List.mem_flatMap.mpr ⟨(b, cur), hm, hMem⟩
    have hcross (a : LownerCutGroup) (ha : a ∈ todo) (d : LownerCutGroup) (hd : d ∈ next) :
        a.form.eval x ≠ d.form.eval x := by
      rcases List.mem_cons.mp (hPerm.mem_iff.mp hd) with rfl | hd
      · exact (hDistinct.1 a ha).symm
      · exact hCross a (List.mem_cons_of_mem _ ha) d hd
    obtain ⟨last, rest, hl, hLast, hPoint, hp, hs⟩ :=
      ih next _ out hStep hOut hAt hcross hDistinct.2 hSort
    refine ⟨last, rest, hl, hLast, hPoint, hp.trans ?_, hs⟩
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      (List.Perm.append_left todo.reverse hPerm)

/-- The actual live-index enumeration contains a branch with the exact
reciprocal floor list and a strictly ordered copy of the distinct cut groups. -/
theorem armLiveSimpleIndex_at (lo hi x : ℚ) (sources : List LownerCutSource)
    (hLo : 0 < lo) (hx : lo < x ∧ x < hi)
    (hAway : ∀ s ∈ sources, s.intercept = 0 ∨
      (⌊s.slope + s.intercept / x⌋ : ℚ) < s.slope + s.intercept / x) :
    let floors := sources.map (fun s => ⌊s.slope + s.intercept / x⌋)
    let groups := lownerGroupCuts ((sources.zip floors).map fun (s, k) => (s.label, s.cut k))
    groups.interior.Pairwise (fun a d => a.form.eval x ≠ d.form.eval x) →
    ∃ i ∈ lownerLiveIndices lo hi sources [],
      i.band.Contains x ∧ i.floors = floors ∧
      i.groups.bottom = groups.bottom ∧ i.groups.top = groups.top ∧
      i.groups.interior.Perm groups.interior ∧
      i.groups.interior.Pairwise (fun a d => a.form.eval x < d.form.eval x) := by
  dsimp only
  intro hd
  let floors := sources.map (fun s => ⌊s.slope + s.intercept / x⌋)
  let groups := lownerGroupCuts ((sources.zip floors).map fun (s, k) => (s.label, s.cut k))
  obtain ⟨b, hb, hV, hAt⟩ := armLiveFloorStates_at lo hi x sources hLo hx hAway
  obtain ⟨out, rest, hm, _, hout, hPerm, hs⟩ :=
    armOrder_run_at groups.interior [] [(b, [])] b x List.mem_cons_self hV hAt
      (by simp) hd (by simp)
  let i : LownerFormulaIndex := ⟨out, floors, [], { groups with interior := rest }⟩
  have hi' : i ∈ lownerLiveIndices lo hi sources [] := by
    rw [lownerLiveIndices, ite_eq_left ⟨hLo, hx.1.trans hx.2⟩]
    apply List.mem_flatMap.mpr
    refine ⟨(b, floors.reverse), hb, ?_⟩
    simp only [List.reverse_reverse, List.foldl_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact List.mem_map.mpr ⟨(out, rest), hm, rfl⟩
  refine ⟨i, hi', hout, rfl, rfl, rfl, ?_, hs⟩
  have hPerm' : rest.Perm groups.interior.reverse := by simpa only [List.append_nil] using hPerm
  exact hPerm'.trans (List.reverse_perm _)

#print axioms armLiveFloorStates_at
#print axioms armLiveSimpleIndex_at

end CatalanCore.Uniform.Content.Generic.UR
