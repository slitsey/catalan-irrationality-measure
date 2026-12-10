module

public import CatalanCore.Uniform.Content.Machine.HeadCompile
public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityClip

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile
open GuardedDensity

open MeasureTheory Set Filter

theorem clipped_eq {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) :
    clipped lo hi gs v = if (guardedClip lo hi gs).live then
      [⟨(guardedClip lo hi gs).lower.toRat,(guardedClip lo hi gs).upper.toRat,v⟩] else [] := by
  by_cases h : (guardedClip lo hi gs).live = true <;>
    simp [clipped,GuardedAffineTerm.emit,h]

theorem clipped_length {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) :
    (clipped lo hi gs v).length ≤ 1 := by
  rw [clipped_eq]
  split <;> simp

theorem clipped_ordered {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) :
    Run.Ordered (clipped lo hi gs v) := by
  rw [clipped_eq]
  split <;> simp [Run.Ordered]

theorem clipped_mem {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α)
    (r : Run α) (hr : r ∈ clipped lo hi gs v) :
    lo ≤ r.lower ∧ r.lower < r.upper ∧ r.upper ≤ hi ∧ r.value = v := by
  rw [clipped_eq] at hr
  split at hr
  · rename_i hv
    have hb := guardedClip_bounds lo hi gs
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨(hb.2.2 hv).1,(RootFraction.toRat_lt _ _ hb.1 hb.2.1).mp hv,(hb.2.2 hv).2,rfl⟩
  · simp at hr

/-- Open clipped supports satisfy the original guards; only the converse is a.e. -/
theorem clipped_active_sound {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α)
    (r : Run α) (hr : r ∈ clipped lo hi gs v) (x : ℝ) (hx : r.Active x) :
    x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard gs x := by
  rw [clipped_eq] at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst r
    obtain ⟨hwin,hgs⟩ := (guardedClip_mem lo hi gs x).mp hx
    refine ⟨hwin,?_⟩
    intro g hg
    have hint := (scaledAtom_interior g x).mp (hgs g hg)
    rcases hint with hint | ⟨hs,hi,hstrict⟩
    · unfold RootAtom.holds
      split
      · exact hint
      · exact hint.le
    · simp [RootAtom.holds,hs,hi,hstrict]
  · simp at hr

theorem clipped_active_ae {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) :
    ∀ᵐ x : ℝ, (∃ r ∈ clipped lo hi gs v, r.Active x ∧ r.value = v) ↔
      x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard gs x := by
  filter_upwards [guardedClip_mem_ae lo hi gs] with x hx
  rw [clipped_eq]
  split
  · simpa [Run.Active] using hx
  · rename_i hnot
    have hb := guardedClip_bounds lo hi gs
    have hno : ¬x ∈ Ioo ((guardedClip lo hi gs).lower.toRat : ℝ)
        ((guardedClip lo hi gs).upper.toRat : ℝ) := by
      intro hm
      have hq := Rat.cast_lt.mp (hm.1.trans hm.2)
      exact hnot ((RootFraction.toRat_lt _ _ hb.1 hb.2.1).mpr hq)
    have hw : ¬(x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ rootGuard gs x) := fun h => hno (hx.mpr h)
    exact iff_of_false (by simp) hw

theorem floorRuns_sound (env : List ℤ) (lo hi : ℚ) (a : Affine)
    (r : Run ℤ) (hr : r ∈ floorRuns env lo hi a) (x : ℝ)
    (hx : r.Active x) (hx0 : 0 < x) : r.value = ⌊a.cont env x⌋ := by
  unfold floorRuns at hr
  have hm := (List.mergeSort_perm _ _).mem_iff.mp hr
  obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp hm
  have hv := (clipped_mem lo hi _ k r hr).2.2.2
  have hg := (clipped_active_sound lo hi _ k r hr x hx).2
  rw [floorBranch_holds a env k x hx0] at hg
  exact hv.trans hg.symm

theorem floorRuns_bounds (env : List ℤ) (lo hi : ℚ) (a : Affine)
    (r : Run ℤ) (hr : r ∈ floorRuns env lo hi a) :
    lo ≤ r.lower ∧ r.lower < r.upper ∧ r.upper ≤ hi := by
  unfold floorRuns at hr
  have hm := (List.mergeSort_perm _ _).mem_iff.mp hr
  obtain ⟨k,hk,hr⟩ := List.mem_flatMap.mp hm
  have h := clipped_mem lo hi _ k r hr
  exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem affineQ_cast (a : Affine) (env : List ℤ) (x : ℚ) :
    (affineQ a env x : ℝ) = a.cont env (x : ℝ) := by
  cases hc : a.coord <;> simp [affineQ,Affine.cont,hc]

/-- Endpoint floors bound every floor on an affine segment, independently of
intercept magnitude and of the sign of the slope. -/
theorem floor_affine_between (a b l r x : ℝ) (hx : l ≤ x ∧ x ≤ r) :
    Min.min ⌊a+b*l⌋ ⌊a+b*r⌋ ≤ ⌊a+b*x⌋ ∧
      ⌊a+b*x⌋ ≤ Max.max ⌊a+b*l⌋ ⌊a+b*r⌋ := by
  by_cases hb : 0 ≤ b
  · have hl := Int.floor_mono (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx.1 hb))
    have hr := Int.floor_mono (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx.2 hb))
    exact ⟨(min_le_left _ _).trans hl,hr.trans (le_max_right _ _)⟩
  · have hb' : b ≤ 0 := (lt_of_not_ge hb).le
    have hl := Int.floor_mono (add_le_add (le_refl a) (mul_le_mul_of_nonpos_left hx.2 hb'))
    have hr := Int.floor_mono (add_le_add (le_refl a) (mul_le_mul_of_nonpos_left hx.1 hb'))
    exact ⟨(min_le_right _ _).trans hl,hr.trans (le_max_left _ _)⟩

theorem floor_cont_between (a : Affine) (env : List ℤ) (lo hi : ℚ) (x : ℝ)
    (hlo : 0 < lo) (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)) :
    Min.min ⌊affineQ a env lo⌋ ⌊affineQ a env hi⌋ ≤ ⌊a.cont env x⌋ ∧
      ⌊a.cont env x⌋ ≤ Max.max ⌊affineQ a env lo⌋ ⌊affineQ a env hi⌋ := by
  have he (q : ℚ) : ⌊a.cont env (q : ℝ)⌋ = ⌊affineQ a env q⌋ := by
    rw [←affineQ_cast]
    exact Rat.floor_cast _
  have hlR : (0 : ℝ) < lo := Rat.cast_pos.mpr hlo
  have hxR : 0 < x := hlR.trans_le hx.1
  have hel := he lo
  have her := he hi
  cases hc : a.coord
  · have h := floor_affine_between (a.intercept.eval env : ℝ) (a.slope.eval env : ℝ)
      (lo : ℝ) (hi : ℝ) x hx
    simp only [Affine.cont,hc] at hel her ⊢
    rw [←hel,←her]
    exact h
  · have hinvhi := inv_anti₀ hxR hx.2
    have hinvlo := inv_anti₀ hlR hx.1
    have h := floor_affine_between (a.intercept.eval env : ℝ) (a.slope.eval env : ℝ)
      (hi : ℝ)⁻¹ (lo : ℝ)⁻¹ x⁻¹ ⟨hinvhi,hinvlo⟩
    simp only [Affine.cont,hc] at hel her ⊢
    rw [←hel,←her]
    simpa only [min_comm,max_comm] using h

/-- Every head point outside the finite guard seams is covered by its actual floor.
The endpoint range is sufficient; no symmetric intercept-sized range is scanned. -/
theorem floorRuns_cover (env : List ℤ) (lo hi : ℚ) (a : Affine) (hlo : 0 < lo) :
    ∀ᵐ x : ℝ, x ∈ Ioo (lo : ℝ) (hi : ℝ) →
      ∃ r ∈ floorRuns env lo hi a, r.Active x ∧ r.value = ⌊a.cont env x⌋ := by
  have hall : ∀ᵐ x : ℝ, ∀ k : ℤ,
      (∃ r ∈ clipped lo hi [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] k,
        r.Active x ∧ r.value = k) ↔
      x ∈ Ioo (lo : ℝ) (hi : ℝ) ∧
        rootGuard [a.threshold env k false,negateAtom (a.threshold env (k+1) false)] x :=
    ae_all_iff.mpr (fun k => clipped_active_ae lo hi _ k)
  filter_upwards [hall] with x hall hx
  have hx0 : 0 < x := (Rat.cast_pos.mpr hlo).trans hx.1
  let k : ℤ := ⌊a.cont env x⌋
  have hk := (mem_indices_iff _ _ k).mpr (floor_cont_between a env lo hi x hlo ⟨hx.1.le,hx.2.le⟩)
  have hg := (floorBranch_holds a env k x hx0).mpr (Eq.refl k)
  obtain ⟨r,hr,hax,hv⟩ := (hall k).mpr ⟨hx,hg⟩
  refine ⟨r,?_,hax,hv⟩
  unfold floorRuns
  exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_flatMap.mpr ⟨k,hk,hr⟩)

theorem floorRuns_distinct (env : List ℤ) (lo hi : ℚ) (a : Affine) :
    (floorRuns env lo hi a).Pairwise (fun r s => r.value ≠ s.value) := by
  unfold floorRuns
  apply List.Perm.pairwise (List.mergeSort_perm _ _).symm
  · apply List.pairwise_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro k hk
      rw [clipped_eq]
      split <;> simp
    · refine List.Pairwise.imp ?_ (indices_nodup _ _)
      intro k j hkj r hr s hs
      rw [(clipped_mem lo hi _ k r hr).2.2.2,(clipped_mem lo hi _ j s hs).2.2.2]
      exact hkj
  · intro r s h
    exact h.symm

theorem floorRuns_lower_sorted (env : List ℤ) (lo hi : ℚ) (a : Affine) :
    (floorRuns env lo hi a).Pairwise (fun r s => r.lower ≤ s.lower) := by
  unfold floorRuns
  refine List.Pairwise.imp (R := fun r s : Run ℤ => decide (r.lower ≤ s.lower) = true)
    (fun h => of_decide_eq_true h) ?_
  exact List.pairwise_mergeSort (le := fun r s : Run ℤ => decide (r.lower ≤ s.lower))
    (by intro r s t; simp only [decide_eq_true_eq]; exact le_trans)
    (by intro r s; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) _

/-- Distinct floor values cannot overlap. Sorting their lower endpoints therefore
orders their upper endpoints too, which is the invariant required by the merge. -/
theorem floorRuns_ordered (env : List ℤ) (lo hi : ℚ) (a : Affine) (hlo : 0 < lo) :
    Run.Ordered (floorRuns env lo hi a) := by
  apply List.Pairwise.imp_of_mem ?_ ((floorRuns_lower_sorted env lo hi a).and
    (floorRuns_distinct env lo hi a))
  intro r s hr hs hpair
  by_contra hbad
  have hbad : s.lower < r.upper := lt_of_not_ge hbad
  have hb := floorRuns_bounds env lo hi a s hs
  have hlt : (s.lower : ℝ) < Min.min (r.upper : ℝ) (s.upper : ℝ) := by
    exact lt_min (by exact_mod_cast hbad) (by exact_mod_cast hb.2.1)
  let x : ℝ := ((s.lower : ℝ)+Min.min (r.upper : ℝ) (s.upper : ℝ))/2
  have hxlo : (s.lower : ℝ) < x := by dsimp [x]; linarith only [hlt]
  have hxhi : x < Min.min (r.upper : ℝ) (s.upper : ℝ) := by dsimp [x]; linarith only [hlt]
  have hx0 : 0 < x := (Rat.cast_pos.mpr hlo).trans_le
    ((show (lo : ℝ) ≤ s.lower by exact_mod_cast hb.1).trans hxlo.le)
  have hrx : r.Active x := ⟨(show (r.lower : ℝ) ≤ s.lower by exact_mod_cast hpair.1).trans_lt hxlo,
    hxhi.trans_le (min_le_left _ _)⟩
  have hsx : s.Active x := ⟨hxlo,hxhi.trans_le (min_le_right _ _)⟩
  exact hpair.2 ((floorRuns_sound env lo hi a r hr x hrx hx0).trans
    (floorRuns_sound env lo hi a s hs x hsx hx0).symm)

theorem single_partition {α : Type} (lo hi : ℚ) (v : α) :
    Run.Partition lo hi (single lo hi v) := by
  unfold single
  split
  · rename_i hwin
    refine ⟨by simp [Run.Ordered],?_,?_⟩
    · intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact ⟨le_refl _,hwin,le_refl _⟩
    · exact Filter.Eventually.of_forall (fun x hx => ⟨⟨lo,hi,v⟩,by simp,hx⟩)
  · rename_i hwin
    refine ⟨by simp [Run.Ordered],by simp,?_⟩
    apply Filter.Eventually.of_forall
    intro x hx
    exact False.elim (hwin (by exact_mod_cast hx.1.trans hx.2))

theorem single_value {α : Type} (lo hi : ℚ) (v : α) (r : Run α)
    (hr : r ∈ single lo hi v) : r.value = v := by
  unfold single at hr
  split at hr
  · simp only [List.mem_singleton] at hr
    subst r
    rfl
  · simp at hr

theorem floorRuns_partition (env : List ℤ) (lo hi : ℚ) (a : Affine) (hlo : 0 < lo) :
    Run.Partition lo hi (floorRuns env lo hi a) := by
  refine ⟨floorRuns_ordered env lo hi a hlo,floorRuns_bounds env lo hi a,?_⟩
  filter_upwards [floorRuns_cover env lo hi a hlo] with x hx hw
  obtain ⟨r,hr,hx,_⟩ := hx hw
  exact ⟨r,hr,hx⟩

theorem integerRuns_partition (env : List ℤ) (lo hi : ℚ) (a : IExpr) (hlo : 0 < lo) :
    Run.Partition lo hi (integerRuns env lo hi a) := by
  induction a with
  | coefficient c => exact single_partition lo hi (c.eval env)
  | floor a => exact floorRuns_partition env lo hi a hlo
  | add a b ha hb => exact Run.partition_overlay (·+·) lo hi _ _ ha hb
  | neg a ha => exact Run.partition_map (-·) lo hi _ ha
  | mul a b ha hb => exact Run.partition_overlay (·*·) lo hi _ _ ha hb
  | mod a m ha => exact Run.partition_map (· % (m : ℤ)) lo hi _ ha

theorem integerRuns_sound (env : List ℤ) (lo hi : ℚ) (a : IExpr) (hlo : 0 < lo)
    (r : Run ℤ) (hr : r ∈ integerRuns env lo hi a) (x : ℝ) (hx : r.Active x) :
    r.value = a.cont env x := by
  induction a generalizing r with
  | coefficient c => exact single_value lo hi (c.eval env) r hr
  | floor a =>
    have hb := floorRuns_bounds env lo hi a r hr
    have hx0 := (Rat.cast_pos.mpr hlo).trans_le
      ((show (lo : ℝ) ≤ r.lower by exact_mod_cast hb.1).trans hx.1.le)
    exact floorRuns_sound env lo hi a r hr x hx hx0
  | add a b ha hb =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound (·+·) _ _ r hr
    have h := Run.overlap_active (·+·) p q r hr x hx
    change r.value = a.cont env x+b.cont env x
    rw [h.2.2,ha p hp h.1,hb q hq h.2.1]
  | neg a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    simpa only [Run.map,IExpr.cont] using congrArg (fun z : ℤ => -z) (ha p hp hx)
  | mul a b ha hb =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound (·*·) _ _ r hr
    have h := Run.overlap_active (·*·) p q r hr x hx
    change r.value = a.cont env x*b.cont env x
    rw [h.2.2,ha p hp h.1,hb q hq h.2.1]
  | mod a m ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    simpa only [Run.map,IExpr.cont] using congrArg (fun z : ℤ => z % (m : ℤ)) (ha p hp hx)

theorem clipped_distinct {α : Type} (lo hi : ℚ) (gs : List RootAtom) (v : α) :
    (clipped lo hi gs v).Pairwise (fun r s => r.value ≠ s.value) := by
  rw [clipped_eq]
  split <;> simp

theorem atomRuns_bounds (lo hi : ℚ) (g : RootAtom) (r : Run Bool)
    (hr : r ∈ atomRuns lo hi g) : lo ≤ r.lower ∧ r.lower < r.upper ∧ r.upper ≤ hi := by
  unfold atomRuns at hr
  have hm := (List.mergeSort_perm _ _).mem_iff.mp hr
  rcases List.mem_append.mp hm with hr | hr
  · have h := clipped_mem lo hi [g] true r hr
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · have h := clipped_mem lo hi [negateAtom g] false r hr
    exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem atomRuns_sound (lo hi : ℚ) (g : RootAtom) (r : Run Bool)
    (hr : r ∈ atomRuns lo hi g) (x : ℝ) (hx : r.Active x) :
    r.value = true ↔ g.holds x := by
  unfold atomRuns at hr
  have hm := (List.mergeSort_perm _ _).mem_iff.mp hr
  rcases List.mem_append.mp hm with hr | hr
  · have hv := (clipped_mem lo hi [g] true r hr).2.2.2
    have hg := (clipped_active_sound lo hi [g] true r hr x hx).2
    have hg : g.holds x := hg g (by simp)
    simp [hv,hg]
  · have hv := (clipped_mem lo hi [negateAtom g] false r hr).2.2.2
    have hg := (clipped_active_sound lo hi [negateAtom g] false r hr x hx).2
    have hg : ¬g.holds x := (negateAtom_holds g x).mp (hg (negateAtom g) (by simp))
    simp [hv,hg]

theorem atomRuns_distinct (lo hi : ℚ) (g : RootAtom) :
    (atomRuns lo hi g).Pairwise (fun r s => r.value ≠ s.value) := by
  unfold atomRuns
  apply List.Perm.pairwise (List.mergeSort_perm _ _).symm
  · apply List.pairwise_append.mpr
    refine ⟨clipped_distinct lo hi [g] true,clipped_distinct lo hi [negateAtom g] false,?_⟩
    intro r hr s hs
    rw [(clipped_mem lo hi [g] true r hr).2.2.2,
      (clipped_mem lo hi [negateAtom g] false s hs).2.2.2]
    decide
  · intro r s h
    exact h.symm

theorem atomRuns_partition (lo hi : ℚ) (g : RootAtom) :
    Run.Partition lo hi (atomRuns lo hi g) := by
  have hd := atomRuns_distinct lo hi g
  refine ⟨?_,atomRuns_bounds lo hi g,?_⟩
  · apply Run.ordered_of_sorted_distinct _ (Run.lower_sorted _) hd
      (fun r hr => (atomRuns_bounds lo hi g r hr).2.1)
    intro r hr s hs x hrx hsx
    have h := (atomRuns_sound lo hi g r hr x hrx).trans (atomRuns_sound lo hi g s hs x hsx).symm
    cases hv : r.value <;> cases hw : s.value <;> simp_all
  · filter_upwards [clipped_active_ae lo hi [g] true,
      clipped_active_ae lo hi [negateAtom g] false] with x ht hf hw
    classical
    by_cases hg : g.holds x
    · obtain ⟨r,hr,hx,_⟩ := ht.mpr ⟨hw,by simpa [rootGuard] using hg⟩
      refine ⟨r,?_,hx⟩
      exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ hr)
    · have hng := (negateAtom_holds g x).mpr hg
      obtain ⟨r,hr,hx,_⟩ := hf.mpr ⟨hw,by simpa [rootGuard] using hng⟩
      refine ⟨r,?_,hx⟩
      exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_right _ hr)

theorem guardRuns_partition (env : List ℤ) (lo hi : ℚ) (g : Guard) (hlo : 0 < lo) :
    Run.Partition lo hi (guardRuns env lo hi g) := by
  induction g with
  | affine a strict => exact atomRuns_partition lo hi (a.threshold env 0 strict)
  | integer a b strict =>
    exact Run.partition_overlay _ lo hi _ _
      (integerRuns_partition env lo hi a hlo) (integerRuns_partition env lo hi b hlo)
  | and a b ha hb => exact Run.partition_overlay (· && ·) lo hi _ _ ha hb
  | or a b ha hb => exact Run.partition_overlay (· || ·) lo hi _ _ ha hb
  | not a ha => exact Run.partition_map (!·) lo hi _ ha

theorem guardRuns_sound (env : List ℤ) (lo hi : ℚ) (g : Guard) (hlo : 0 < lo)
    (r : Run Bool) (hr : r ∈ guardRuns env lo hi g) (x : ℝ) (hx : r.Active x) :
    r.value = true ↔ g.cont env x := by
  induction g generalizing r with
  | affine a strict =>
    have hb := atomRuns_bounds lo hi (a.threshold env 0 strict) r hr
    have hx0 := (Rat.cast_pos.mpr hlo).trans_le
      ((show (lo : ℝ) ≤ r.lower by exact_mod_cast hb.1).trans hx.1.le)
    exact (atomRuns_sound lo hi (a.threshold env 0 strict) r hr x hx).trans
      (by simpa only [Guard.cont,Int.cast_zero] using a.threshold_holds env 0 strict x hx0)
  | integer a b strict =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound _ _ _ r hr
    have h := Run.overlap_active _ p q r hr x hx
    have ha := integerRuns_sound env lo hi a hlo p hp x h.1
    have hb := integerRuns_sound env lo hi b hlo q hq x h.2.1
    simp only [Guard.cont,h.2.2,ha,hb]
    cases strict <;> simp
  | and a b ha hb =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound (· && ·) _ _ r hr
    have h := Run.overlap_active (· && ·) p q r hr x hx
    simp only [Guard.cont,h.2.2,Bool.and_eq_true,ha p hp h.1,hb q hq h.2.1]
  | or a b ha hb =>
    obtain ⟨p,hp,q,hq,hr⟩ := Run.overlay_sound (· || ·) _ _ r hr
    have h := Run.overlap_active (· || ·) p q r hr x hx
    simp only [Guard.cont,h.2.2,Bool.or_eq_true,ha p hp h.1,hb q hq h.2.1]
  | not a ha =>
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have h := ha p hp hx
    cases hv : p.value <;> simp_all [Run.map,Guard.cont]

theorem crossing_meets (a b : Form) (c : ℚ) (hc : crossing a b = some c) :
    formValue a (c : ℝ) = formValue b (c : ℝ) := by
  unfold crossing at hc
  split at hc
  · contradiction
  · rename_i hv
    injection hc with he
    subst c
    have hd : a.v-b.v ≠ 0 := sub_ne_zero.mpr hv
    have hq : a.u+a.v*((b.u-a.u)/(a.v-b.v)) = b.u+b.v*((b.u-a.u)/(a.v-b.v)) := by
      field_simp
      <;> ring
    unfold formValue
    exact_mod_cast hq

theorem form_difference_factor (a b : Form) (c x : ℝ)
    (hc : formValue a c = formValue b c) :
    formValue a x-formValue b x = ((a.v : ℝ)-(b.v : ℝ))*(x-c) := by
  unfold formValue at *
  nlinarith only [hc]

theorem comparison_same_side (a b : Form) (c t x : ℝ)
    (hc : formValue a c = formValue b c)
    (hside : (t<c ∧ x<c) ∨ (c<t ∧ c<x)) :
    formValue a t ≤ formValue b t ↔ formValue a x ≤ formValue b x := by
  conv_lhs => rw [←sub_nonpos,form_difference_factor a b c t hc]
  conv_rhs => rw [←sub_nonpos,form_difference_factor a b c x hc]
  rcases hside with ⟨ht,hx⟩ | ⟨ht,hx⟩
  · by_cases hv : 0 ≤ (a.v : ℝ)-(b.v : ℝ)
    · exact iff_of_true (mul_nonpos_of_nonneg_of_nonpos hv (sub_neg.mpr ht).le)
        (mul_nonpos_of_nonneg_of_nonpos hv (sub_neg.mpr hx).le)
    · have hn := lt_of_not_ge hv
      exact iff_of_false (not_le_of_gt (mul_pos_of_neg_of_neg hn (sub_neg.mpr ht)))
        (not_le_of_gt (mul_pos_of_neg_of_neg hn (sub_neg.mpr hx)))
  · by_cases hv : 0 ≤ (a.v : ℝ)-(b.v : ℝ)
    · by_cases hz : (a.v : ℝ)-(b.v : ℝ) = 0
      · simp [hz]
      · have hp : 0 < (a.v : ℝ)-(b.v : ℝ) := lt_of_le_of_ne hv (Ne.symm hz)
        exact iff_of_false (not_le_of_gt (mul_pos hp (sub_pos.mpr ht)))
          (not_le_of_gt (mul_pos hp (sub_pos.mpr hx)))
    · exact iff_of_true (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge hv).le (sub_pos.mpr ht).le)
        (mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge hv).le (sub_pos.mpr hx).le)

theorem formQ_cast (f : Form) (t : ℚ) : (formQ f t : ℝ) = formValue f (t : ℝ) := by
  simp [formQ,formValue]

theorem parallel_comparison (a b : Form) (hv : a.v = b.v) (t : ℚ) (x : ℝ) :
    formQ a t ≤ formQ b t ↔ formValue a x ≤ formValue b x := by
  simp only [formQ,formValue,hv,add_le_add_iff_right,Rat.cast_le]

theorem pick_correct (isMin : Bool) (a b : Form) (t : ℚ) (x : ℝ)
    (hab : formQ a t ≤ formQ b t ↔ formValue a x ≤ formValue b x)
    (hba : formQ b t ≤ formQ a t ↔ formValue b x ≤ formValue a x) :
    formValue (pick isMin a b t) x =
      if isMin then Min.min (formValue a x) (formValue b x)
      else Max.max (formValue a x) (formValue b x) := by
  cases isMin
  · by_cases h : formQ b t ≤ formQ a t
    · simpa [pick,h] using (max_eq_left (hba.mp h)).symm
    · simpa [pick,h] using (max_eq_right (le_of_not_ge (fun he => h (hba.mpr he)))).symm
  · by_cases h : formQ a t ≤ formQ b t
    · simpa [pick,h] using (min_eq_left (hab.mp h)).symm
    · simpa [pick,h] using (min_eq_right (le_of_not_ge (fun he => h (hab.mpr he)))).symm

/-- On either side of a genuine crossing, the midpoint comparison selects exactly
the same affine branch as every point of that live subinterval. -/
theorem pick_correct_same_side (isMin : Bool) (a b : Form) (c t : ℚ) (x : ℝ)
    (hc : crossing a b = some c)
    (hside : ((t : ℝ)<c ∧ x<c) ∨ ((c : ℝ)<t ∧ (c : ℝ)<x)) :
    formValue (pick isMin a b t) x =
      if isMin then Min.min (formValue a x) (formValue b x)
      else Max.max (formValue a x) (formValue b x) := by
  apply pick_correct
  · have h := comparison_same_side a b (c : ℝ) (t : ℝ) x (crossing_meets a b c hc) hside
    simpa only [←formQ_cast,Rat.cast_le] using h
  · have h := comparison_same_side b a (c : ℝ) (t : ℝ) x (crossing_meets a b c hc).symm hside
    simpa only [←formQ_cast,Rat.cast_le] using h

theorem extremumRun_partition (isMin : Bool) (p : Run (Form × Form)) :
    Run.Partition p.lower p.upper (extremumRun isMin p) := by
  dsimp only [extremumRun]
  cases hc : crossing p.value.1 p.value.2 with
  | none =>
    simp only [hc]
    exact single_partition _ _ _
  | some c =>
    simp only [hc]
    split
    · rename_i hinside
      refine ⟨by simp [Run.Ordered],?_,?_⟩
      · intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨le_refl _,hinside.1,hinside.2.le⟩
        · exact ⟨hinside.1.le,hinside.2,le_refl _⟩
      · filter_upwards [volume.ae_ne (c : ℝ)] with x hxne hx
        by_cases hxc : x < (c : ℝ)
        · exact ⟨⟨p.lower,c,pick isMin p.value.1 p.value.2 ((p.lower+c)/2)⟩,List.mem_cons_self,⟨hx.1,hxc⟩⟩
        · have hcx : (c : ℝ) < x := lt_of_le_of_ne (le_of_not_gt hxc) (Ne.symm hxne)
          exact ⟨⟨c,p.upper,pick isMin p.value.1 p.value.2 ((c+p.upper)/2)⟩,by simp,⟨hcx,hx.2⟩⟩
    · exact single_partition _ _ _

theorem extrema_partition (isMin : Bool) (lo hi : ℚ) (as bs : List (Run Form))
    (ha : Run.Partition lo hi as) (hb : Run.Partition lo hi bs) :
    Run.Partition lo hi (extrema isMin as bs) :=
  Run.partition_refine lo hi _ _ (Run.partition_overlay Prod.mk lo hi as bs ha hb)
    (fun p _ => extremumRun_partition isMin p)

theorem extremumRun_sound (isMin : Bool) (p : Run (Form × Form)) (r : Run Form)
    (hr : r ∈ extremumRun isMin p) (x : ℝ) (hx : r.Active x) :
    formValue r.value x = if isMin then Min.min (formValue p.value.1 x) (formValue p.value.2 x)
      else Max.max (formValue p.value.1 x) (formValue p.value.2 x) := by
  simp only [extremumRun] at hr
  cases hc : crossing p.value.1 p.value.2 with
  | none =>
    simp only [hc] at hr
    have hv : p.value.1.v = p.value.2.v := by
      unfold crossing at hc
      split at hc
      · assumption
      · contradiction
    rw [single_value _ _ _ r hr]
    exact pick_correct isMin _ _ _ x (parallel_comparison _ _ hv _ x)
      (parallel_comparison _ _ hv.symm _ x)
  | some c =>
    simp only [hc] at hr
    split at hr
    · rename_i hinside
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · apply pick_correct_same_side isMin _ _ c _ x hc
        apply Or.inl
        refine ⟨?_,hx.2⟩
        exact_mod_cast (show (p.lower+c)/2 < c by linarith only [hinside.1])
      · apply pick_correct_same_side isMin _ _ c _ x hc
        apply Or.inr
        refine ⟨?_,hx.1⟩
        exact_mod_cast (show c < (c+p.upper)/2 by linarith only [hinside.2])
    · rename_i houtside
      have hb := (single_partition p.lower p.upper
        (pick isMin p.value.1 p.value.2 ((p.lower+p.upper)/2))).bounds r hr
      have hwin : p.lower < p.upper := hb.1.trans_lt (hb.2.1.trans_le hb.2.2)
      have hxlo : (p.lower : ℝ) < x :=
        (show (p.lower : ℝ) ≤ r.lower by exact_mod_cast hb.1).trans_lt hx.1
      have hxhi : x < (p.upper : ℝ) :=
        hx.2.trans_le (show (r.upper : ℝ) ≤ p.upper by exact_mod_cast hb.2.2)
      rw [single_value _ _ _ r hr]
      apply pick_correct_same_side isMin _ _ c _ x hc
      by_cases hcl : c ≤ p.lower
      · apply Or.inr
        have hmid : c < (p.lower+p.upper)/2 := by linarith only [hcl,hwin]
        exact ⟨by exact_mod_cast hmid,(show (c : ℝ) ≤ p.lower by exact_mod_cast hcl).trans_lt hxlo⟩
      · apply Or.inl
        have huc : p.upper ≤ c := le_of_not_gt (fun hcu => houtside ⟨lt_of_not_ge hcl,hcu⟩)
        have hmid : (p.lower+p.upper)/2 < c := by linarith only [huc,hwin]
        exact ⟨by exact_mod_cast hmid,hxhi.trans_le (by exact_mod_cast huc)⟩

theorem compileAt_partition (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0 < lo) :
    Run.Partition lo hi (compileAt env lo hi E) := by
  induction E generalizing env lo hi with
  | affine a b offset => exact single_partition lo hi _
  | integer a => exact Run.partition_map _ lo hi _ (integerRuns_partition env lo hi a hlo)
  | add a b ha hb => exact Run.partition_overlay addForms lo hi _ _ (ha env lo hi hlo) (hb env lo hi hlo)
  | scale c a ha => exact Run.partition_map _ lo hi _ (ha env lo hi hlo)
  | indexScale c a ha => exact Run.partition_map _ lo hi _ (ha env lo hi hlo)
  | choose g a b ha hb =>
    apply Run.partition_refine lo hi (guardRuns env lo hi g) _ (guardRuns_partition env lo hi g hlo)
    intro p hp
    have hpl : 0 < p.lower := hlo.trans_le ((guardRuns_partition env lo hi g hlo).bounds p hp).1
    cases p.value
    · exact hb env p.lower p.upper hpl
    · exact ha env p.lower p.upper hpl
  | min a b ha hb => exact extrema_partition true lo hi _ _ (ha env lo hi hlo) (hb env lo hi hlo)
  | max a b ha hb => exact extrema_partition false lo hi _ _ (ha env lo hi hlo) (hb env lo hi hlo)
  | sum l h body ih =>
    have hbounds := Run.partition_overlay Prod.mk lo hi _ _
      (integerRuns_partition env lo hi l hlo) (integerRuns_partition env lo hi h hlo)
    apply Run.partition_refine lo hi _ _ hbounds
    intro p hp
    have hpl : 0 < p.lower := hlo.trans_le (hbounds.bounds p hp).1
    apply Run.partition_fold addForms p.lower p.upper _ _ _ (single_partition p.lower p.upper _)
    intro i hi'
    exact ih (i::env) p.lower p.upper hpl
  | labels order body ih =>
    apply Run.partition_fold addForms lo hi _ _ _ (single_partition lo hi _)
    intro i hi'
    exact ih (i::env) lo hi hlo
  | residue a => exact Run.partition_map _ lo hi _ (floorRuns_partition env lo hi a.toAffine hlo)

#print axioms compileAt_partition
#print axioms extremumRun_partition
#print axioms extremumRun_sound
#print axioms guardRuns_partition
#print axioms guardRuns_sound
#print axioms integerRuns_partition
#print axioms integerRuns_sound
#print axioms clipped_active_sound
#print axioms clipped_active_ae

end CatalanCore.Uniform.Content.Generic.UR.GExpr.HeadCompile
