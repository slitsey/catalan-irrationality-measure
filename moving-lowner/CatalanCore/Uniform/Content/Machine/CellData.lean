module

public import CatalanCore.Uniform.Content.Generic.UR.IntegrationCells
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityBudget
import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityCompileCorrect

@[expose] public section

/-! Shared proof-only rational-affine cell regularity, relocated without statement changes.
No template or kernel producer evaluates the noncomputable analytic choices below. -/

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open GuardedDensity

private theorem index_mono (a : IExpr) (A B : ℕ) (h : A ≤ B)
    (env : List ℤ) (x : ℝ) (ha : a.FloorBound A env x) : a.FloorBound B env x := by
  induction a with
  | coefficient c => trivial
  | floor a =>
      have hab : (A : ℤ) ≤ B := by exact_mod_cast h
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  | add a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩
  | neg a ih => exact ih ha
  | mul a b iha ihb => exact ⟨iha ha.1, ihb ha.2⟩
  | mod a m ih => exact ih ha

private theorem guard_mono (g : Guard) (A B : ℕ) (h : A ≤ B)
    (env : List ℤ) (x : ℝ) (hg : g.FloorBound A env x) : g.FloorBound B env x := by
  induction g with
  | affine a strict => trivial
  | integer a b strict => exact ⟨index_mono a A B h env x hg.1, index_mono b A B h env x hg.2⟩
  | and a b iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
  | or a b iha ihb => exact ⟨iha hg.1, ihb hg.2⟩
  | not a ih => exact ih hg

theorem profileBFloorBound_mono (E : GExpr) (A B : ℕ) (h : A ≤ B)
    (env : List ℤ) (x : ℝ) (hE : E.FloorBound A env x) : E.FloorBound B env x := by
  classical
  induction E generalizing env with
  | affine a b offset => trivial
  | integer a => exact index_mono a A B h env x hE
  | add a b iha ihb => exact ⟨iha env hE.1, ihb env hE.2⟩
  | scale c a ih => exact ih env hE
  | indexScale c a ih => exact ih env hE
  | choose g a b iha ihb =>
      have hg := guard_mono g A B h env x hE.1
      by_cases hc : g.cont env x
      · exact ⟨hg, by simpa [GExpr.FloorBound, hc] using iha env (by simpa [hc] using hE.2)⟩
      · exact ⟨hg, by simpa [GExpr.FloorBound, hc] using ihb env (by simpa [hc] using hE.2)⟩
  | min a b iha ihb => exact ⟨iha env hE.1, ihb env hE.2⟩
  | max a b iha ihb => exact ⟨iha env hE.1, ihb env hE.2⟩
  | sum lo hi body ih => exact ⟨index_mono lo A B h env x hE.1,
      index_mono hi A B h env x hE.2.1, fun i hi => ih (i :: env) (hE.2.2 i hi)⟩
  | labels order body ih => exact fun i hi => ih (i :: env) (hE i hi)
  | residue a => exact index_mono (.floor a.toAffine) A B h env x hE

private theorem index_bound (a : IExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → a.FloorBound B env x := by
  induction a with
  | coefficient c => exact ⟨0, by intros; trivial⟩
  | floor a =>
      obtain ⟨B, hB⟩ := (IExpr.floor a).exists_compact_bound env b X hb
      refine ⟨B, fun x hbx hxX => ?_⟩
      have hh := abs_le.mp (hB x hbx hxX)
      constructor
      · exact_mod_cast hh.1
      · exact_mod_cast hh.2
  | add a c iha ihc =>
      obtain ⟨A, ha⟩ := iha
      obtain ⟨B, hc⟩ := ihc
      exact ⟨max A B, fun x hbx hxX =>
        ⟨index_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         index_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | neg a ih => exact ih
  | mul a c iha ihc =>
      obtain ⟨A, ha⟩ := iha
      obtain ⟨B, hc⟩ := ihc
      exact ⟨max A B, fun x hbx hxX =>
        ⟨index_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         index_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | mod a m ih => exact ih

private theorem guard_bound (g : Guard) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → g.FloorBound B env x := by
  induction g with
  | affine a strict => exact ⟨0, by intros; trivial⟩
  | integer a c strict =>
      obtain ⟨A, ha⟩ := index_bound a env b X hb
      obtain ⟨B, hc⟩ := index_bound c env b X hb
      exact ⟨max A B, fun x hbx hxX =>
        ⟨index_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         index_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | and a c iha ihc =>
      obtain ⟨A, ha⟩ := iha
      obtain ⟨B, hc⟩ := ihc
      exact ⟨max A B, fun x hbx hxX =>
        ⟨guard_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         guard_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | or a c iha ihc =>
      obtain ⟨A, ha⟩ := iha
      obtain ⟨B, hc⟩ := ihc
      exact ⟨max A B, fun x hbx hxX =>
        ⟨guard_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         guard_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | not a ih => exact ih

private theorem finite_bound (is : List ℤ) (body : GExpr) (env : List ℤ) (b X : ℝ)
    (h : ∀ i ∈ is, ∃ B : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → body.FloorBound B (i :: env) x) :
    ∃ B : ℕ, ∀ i ∈ is, ∀ x : ℝ, b ≤ x → x ≤ X → body.FloorBound B (i :: env) x := by
  induction is with
  | nil => exact ⟨0, by simp⟩
  | cons i is ih =>
      obtain ⟨A, ha⟩ := h i (by simp)
      obtain ⟨B, hc⟩ := ih (fun j hj => h j (by simp [hj]))
      refine ⟨max A B, ?_⟩
      intro j hj x hbx hxX
      rcases List.mem_cons.mp hj with rfl | hj
      · exact profileBFloorBound_mono body A _ (le_max_left _ _) _ x (ha x hbx hxX)
      · exact profileBFloorBound_mono body B _ (le_max_right _ _) _ x (hc j hj x hbx hxX)

/-- Every profile expression has compact floor bounds by its syntax, including bound indices. -/
theorem profileB_exists_floorBound (E : GExpr) (env : List ℤ) (b X : ℝ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ x : ℝ, b ≤ x → x ≤ X → E.FloorBound B env x := by
  classical
  induction E generalizing env with
  | affine a c offset => exact ⟨0, by intros; trivial⟩
  | integer a => exact index_bound a env b X hb
  | add a c iha ihc | min a c iha ihc | max a c iha ihc =>
      obtain ⟨A, ha⟩ := iha env
      obtain ⟨B, hc⟩ := ihc env
      exact ⟨max A B, fun x hbx hxX =>
        ⟨profileBFloorBound_mono a A _ (le_max_left _ _) env x (ha x hbx hxX),
         profileBFloorBound_mono c B _ (le_max_right _ _) env x (hc x hbx hxX)⟩⟩
  | scale c a ih | indexScale c a ih => exact ih env
  | choose g a c iha ihc =>
      obtain ⟨A, ha⟩ := iha env
      obtain ⟨B, hc⟩ := ihc env
      obtain ⟨G, hg⟩ := guard_bound g env b X hb
      let K := max G (max A B)
      refine ⟨K, fun x hbx hxX => ⟨guard_mono g G K (le_max_left _ _) env x (hg x hbx hxX), ?_⟩⟩
      by_cases hh : g.cont env x
      · simpa [hh] using profileBFloorBound_mono a A K
          ((le_max_left A B).trans (le_max_right G _)) env x (ha x hbx hxX)
      · simpa [hh] using profileBFloorBound_mono c B K
          ((le_max_right A B).trans (le_max_right G _)) env x (hc x hbx hxX)
  | sum lo hi body ih =>
      obtain ⟨A, ha⟩ := index_bound lo env b X hb
      obtain ⟨B, hc⟩ := index_bound hi env b X hb
      obtain ⟨K, hk⟩ := IExpr.interval_bound lo hi env b X hb
      let is := GExpr.indices (-(K : ℤ)) K
      obtain ⟨M, hm⟩ := finite_bound is body env b X (fun i _ => ih (i :: env))
      let N := max (max A B) M
      refine ⟨N, fun x hbx hxX =>
        ⟨index_mono lo A N ((le_max_left A B).trans (le_max_left _ _)) env x (ha x hbx hxX),
         index_mono hi B N ((le_max_right A B).trans (le_max_left _ _)) env x (hc x hbx hxX), ?_⟩⟩
      intro i hi'
      have hib := (mem_indices_iff _ _ _).mp hi'
      have hbounds := hk x hbx hxX
      have his : i ∈ is := (mem_indices_iff _ _ _).mpr ⟨by omega, by omega⟩
      exact profileBFloorBound_mono body M N (le_max_right _ _) (i :: env) x (hm i his x hbx hxX)
  | labels order body ih =>
      obtain ⟨M, hm⟩ := finite_bound order body env b X (fun i _ => ih (i :: env))
      exact ⟨M, fun x hbx hxX i hi => hm i hi x hbx hxX⟩
  | residue a => exact index_bound (.floor a.toAffine) env b X hb

theorem profileB_compact (E : GExpr) (X : ℚ) : E.CompactFloorBounds X :=
  fun b hb => profileB_exists_floorBound E [] b X hb



open Set GuardedDensity

private def profileCellEdge (k : ℤ) : ℚ := (2 : ℚ) ^ k

private theorem profileCellEdge_pos (k : ℤ) : 0 < profileCellEdge k :=
  zpow_pos (by norm_num) _

private theorem profileCellEdge_mono : StrictMono (fun k => (profileCellEdge k : ℝ)) := by
  simpa only [profileCellEdge, Rat.cast_zpow, Rat.cast_ofNat] using
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2))

private theorem profileCellBand (x : ℝ) (hx : 0 < x) :
    ∃ k : ℤ, x ∈ Ico (profileCellEdge k : ℝ) (profileCellEdge (k + 1) : ℝ) := by
  simpa only [profileCellEdge, Rat.cast_zpow, Rat.cast_ofNat] using
    (exists_mem_Ico_zpow hx (by norm_num : (1 : ℝ) < 2))

-- Proof-only analytic regularity; never evaluated by a kernel producer.
private noncomputable def profileCellBound (E : GExpr) (k : ℤ) : ℕ :=
  (profileB_compact E (profileCellEdge (k + 1)) (profileCellEdge k : ℝ)
    (Rat.cast_pos.mpr (profileCellEdge_pos k))).choose

private theorem profileCellBound_spec (E : GExpr) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (profileCellEdge k : ℝ) (profileCellEdge (k + 1) : ℝ)) :
    E.FloorBound (profileCellBound E k) [] x :=
  (profileB_compact E (profileCellEdge (k + 1)) (profileCellEdge k : ℝ)
    (Rat.cast_pos.mpr (profileCellEdge_pos k))).choose_spec x hx.1 hx.2

private def profileCellRoot (g : RootAtom) : ℚ := -g.intercept / g.slope

private def profileCellGuards (E : GExpr) (B : ℕ) : List RootAtom :=
  (E.compileAt B []).flatMap Piece.guards

private def profileCellWalls (E : GExpr) (B : ℕ) : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' {q | q ∈ (profileCellGuards E B).map profileCellRoot}

private noncomputable def profileCellBandWalls (E : GExpr) (k : ℤ) : Set ℝ :=
  {(profileCellEdge k : ℝ), (profileCellEdge (k + 1) : ℝ)} ∪
    (profileCellWalls E (profileCellBound E k) ∩
      Icc (profileCellEdge k : ℝ) (profileCellEdge (k + 1) : ℝ))

private theorem profileCellBandWalls_finite (E : GExpr) (k : ℤ) :
    (profileCellBandWalls E k).Finite :=
  (finite_singleton _ |>.insert _).union
    (((profileCellGuards E (profileCellBound E k)).map profileCellRoot).finite_toSet.image
      (fun q : ℚ => (q : ℝ)) |>.inter_of_left _)

private theorem profileCellBandWalls_subset (E : GExpr) (k : ℤ) :
    profileCellBandWalls E k ⊆ Icc (profileCellEdge k : ℝ) (profileCellEdge (k + 1) : ℝ) := by
  intro x hx
  have he := profileCellEdge_mono.monotone (show k ≤ k + 1 by omega)
  rcases hx with hx | hx
  · simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨le_rfl, he⟩
    · exact ⟨he, le_rfl⟩
  · exact hx.2

private theorem profileCell_atom_same (g : RootAtom) {l r x y : ℝ}
    (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hno : (profileCellRoot g : ℝ) ∉ Ioo l r) :
    g.holds x ↔ g.holds y := by
  have hmx : g.slope = 0 → (g.holds x ↔ g.holds y) := by
    intro h
    simp [RootAtom.holds, h]
  by_cases hs : g.slope = 0
  · exact hmx hs
  have hs' : (g.slope : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hs
  have he (z : ℝ) : (g.slope : ℝ) * z + g.intercept =
      (g.slope : ℝ) * (z - (profileCellRoot g : ℝ)) := by
    push_cast [profileCellRoot]
    field_simp
    ring
  generalize hd : (profileCellRoot g : ℝ) = d at *
  have hsign :
      ((0 < x - d ∧ 0 < y - d) ∨ (x - d < 0 ∧ y - d < 0)) := by
    by_cases hl : l < d
    · have hr : r ≤ d := le_of_not_gt fun hh => hno ⟨hl, hh⟩
      exact Or.inr ⟨sub_neg.mpr (hx.2.trans_le hr), sub_neg.mpr (hy.2.trans_le hr)⟩
    · have hl' := le_of_not_gt hl
      exact Or.inl ⟨sub_pos.mpr (hl'.trans_lt hx.1), sub_pos.mpr (hl'.trans_lt hy.1)⟩
  unfold RootAtom.holds
  rw [he x, he y]
  have h (z w : ℝ) (hz : 0 < z) (hw : 0 < w) :
      (0 < (g.slope : ℝ) * z ↔ 0 < (g.slope : ℝ) * w) ∧
      (0 ≤ (g.slope : ℝ) * z ↔ 0 ≤ (g.slope : ℝ) * w) := by
    rw [mul_pos_iff_of_pos_right hz, mul_pos_iff_of_pos_right hw,
      mul_nonneg_iff_of_pos_right hz, mul_nonneg_iff_of_pos_right hw]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have heq :
      (0 < (g.slope : ℝ) * (x - d) ↔ 0 < (g.slope : ℝ) * (y - d)) ∧
      (0 ≤ (g.slope : ℝ) * (x - d) ↔ 0 ≤ (g.slope : ℝ) * (y - d)) := by
    rcases hsign with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h _ _ hx hy
    · rw [← neg_mul_neg (g.slope : ℝ) (x - d), ← neg_mul_neg (g.slope : ℝ) (y - d),
        mul_pos_iff_of_pos_right (neg_pos.mpr hx), mul_pos_iff_of_pos_right (neg_pos.mpr hy),
        mul_nonneg_iff_of_pos_right (neg_pos.mpr hx), mul_nonneg_iff_of_pos_right (neg_pos.mpr hy)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  cases g.strict with
  | false => exact heq.2
  | true => exact heq.1

private theorem profileCell_active_same {ps : List (Piece Form)} {x y : ℝ}
    (h : ∀ p ∈ ps, ∀ g ∈ p.guards, g.holds x ↔ g.holds y) :
    Piece.active x ps = Piece.active y ps := by
  classical
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : rootGuard p.guards x ↔ rootGuard p.guards y :=
      ⟨fun hx g hg => (h p (by simp) g hg).mp (hx g hg),
       fun hy g hg => (h p (by simp) g hg).mpr (hy g hg)⟩
    rw [Piece.active, Piece.active, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), hp]

/-- Every guarded profile expression has rational-affine cells. The guard roots
are collected only in the dyadic interval where their floor bound is used. -/
noncomputable def profileContentCellData (E : GExpr) : CellData E.cont where
  brk := ⋃ k : ℤ, profileCellBandWalls E k
  rat := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rcases hk with hk | ⟨hw, _⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact ⟨profileCellEdge k, rfl⟩
      · exact ⟨profileCellEdge (k + 1), rfl⟩
    · obtain ⟨q, _, rfl⟩ := hw
      exact ⟨q, rfl⟩
  fin := by
    intro lo hi hlo
    by_cases hhi : 0 < hi
    · obtain ⟨a, ha⟩ := profileCellBand lo hlo
      obtain ⟨b, hb⟩ := profileCellBand hi hhi
      refine (Set.Finite.biUnion (Set.finite_Icc (a - 1) b)
        (fun k _ => profileCellBandWalls_finite E k)).subset ?_
      rintro x ⟨hx, hxlo, hxhi⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      have htile := profileCellBandWalls_subset E k hk
      have hak := profileCellEdge_mono.le_iff_le.mp (ha.1.trans (hxlo.trans htile.2))
      have hkb := profileCellEdge_mono.lt_iff_lt.mp (htile.1.trans_lt (hxhi.trans_lt hb.2))
      exact mem_iUnion₂.mpr ⟨k, ⟨by omega, by omega⟩, hk⟩
    · exact finite_empty.subset (fun x ⟨_, hlo', hhi'⟩ =>
        (hhi (hlo.trans_le (hlo'.trans hhi'))).elim)
  affine := by
    intro l r hl hlr hno
    let m := (l + r) / 2
    have hm : m ∈ Ioo l r := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    obtain ⟨k, hk⟩ := profileCellBand m (hl.trans hm.1)
    have hlo : (profileCellEdge k : ℝ) ≤ l := le_of_not_gt fun h =>
      hno _ (mem_iUnion.mpr ⟨k, Or.inl (by simp)⟩) ⟨h, hk.1.trans_lt hm.2⟩
    have hhi : r ≤ (profileCellEdge (k + 1) : ℝ) := le_of_not_gt fun h =>
      hno _ (mem_iUnion.mpr ⟨k, Or.inl (by simp)⟩) ⟨hm.1.trans hk.2, h⟩
    have hsub : Ioo l r ⊆ Icc (profileCellEdge k : ℝ) (profileCellEdge (k + 1) : ℝ) :=
      fun x hx => ⟨hlo.trans hx.1.le, hx.2.le.trans hhi⟩
    let B := profileCellBound E k
    obtain ⟨f, hfm, _⟩ := E.compile_active B [] m (hl.trans hm.1) (profileCellBound_spec E k (hsub hm))
    refine ⟨f.u, f.v, fun x hx => ?_⟩
    obtain ⟨g, hg, hval⟩ := E.compile_active B [] x (hl.trans hx.1) (profileCellBound_spec E k (hsub hx))
    have he := profileCell_active_same (ps := E.compileAt B []) (x := x) (y := m) ?_
    · rw [hg, hfm, List.cons.injEq] at he
      rw [he.1] at hval
      exact hval.symm
    · intro a ha u hu
      refine profileCell_atom_same u hx hm (fun hn => hno _ ?_ hn)
      refine mem_iUnion.mpr ⟨k, Or.inr ⟨?_, hsub hn⟩⟩
      exact ⟨profileCellRoot u, List.mem_map.mpr ⟨u, List.mem_flatMap.mpr ⟨a, ha, hu⟩, rfl⟩, rfl⟩

#print axioms profileBFloorBound_mono
#print axioms profileB_exists_floorBound
#print axioms profileB_compact
#print axioms profileContentCellData

end CatalanCore.Uniform.Content.Generic.UR
