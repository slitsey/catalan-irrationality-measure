module

public import CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCore
import all CatalanCore.Uniform.Content.Machine.SparseCompilerCoreCorrectness
import all CatalanCore.Uniform.Content.Machine.SharedBounds
import all CatalanCore.Uniform.Content.Machine.Integrate

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR
open GuardedDensity MeasureTheory Set Filter
namespace GExpr.ChartCompile

private def Row.Coherent (r : Row) : Prop :=
  r.lowerKey=RootFraction.ofRat r.interval.lower ∧ r.upperKey=RootFraction.ofRat r.interval.upper

private theorem coherent_ofInterval (t : GuardedAffineInterval) : (Row.ofInterval t).Coherent := by
  simp [Row.Coherent,Row.ofInterval]

private theorem ofRat_lt (a b : ℚ) :
    (RootFraction.ofRat a).lt (RootFraction.ofRat b)=true ↔ a<b := by
  have ha : 0<(RootFraction.ofRat a).den := by
    change (0:ℤ)<(a.den:ℤ)
    exact_mod_cast a.den_pos
  have hb : 0<(RootFraction.ofRat b).den := by
    change (0:ℤ)<(b.den:ℤ)
    exact_mod_cast b.den_pos
  have h := RootFraction.toRat_lt (RootFraction.ofRat a) (RootFraction.ofRat b) ha hb
  simpa only [RootFraction.toRat,RootFraction.ofRat,Rat.divInt_eq_div,
    Int.cast_natCast,Rat.num_div_den] using h

private theorem checked_chain (rs : List Row) (lower : ℚ) (key : RootFraction)
    (hkey : key=RootFraction.ofRat lower) (hgood : ∀ r ∈ rs, r.Coherent)
    (hlive : ∀ r ∈ rs, r.interval.lower<r.interval.upper)
    (h : disjointFrom key rs=true) :
    (∀ r ∈ rs, lower≤r.interval.lower) ∧
      rs.Pairwise (fun a b => a.interval.upper≤b.interval.lower) := by
  induction rs generalizing lower key with
  | nil => simp
  | cons a as ih =>
    have hc : (!a.lowerKey.lt key)=true ∧ disjointFrom a.upperKey as=true := by
      simpa only [disjointFrom,Bool.and_eq_true] using h
    have ha := hgood a List.mem_cons_self
    have hcmp : (!(RootFraction.ofRat a.interval.lower).lt (RootFraction.ofRat lower))=true := by
      simpa only [ha.1,hkey] using hc.1
    have hlow : lower≤a.interval.lower := by
      by_contra hn
      have ht := (ofRat_lt a.interval.lower lower).mpr (lt_of_not_ge hn)
      simp [ht] at hcmp
    have hgt : ∀ r ∈ as, r.Coherent := fun r hr => hgood r (List.mem_cons_of_mem _ hr)
    have hlt : ∀ r ∈ as, r.interval.lower<r.interval.upper :=
      fun r hr => hlive r (List.mem_cons_of_mem _ hr)
    have hh := ih a.interval.upper a.upperKey ha.2 hgt hlt hc.2
    refine ⟨?_,List.pairwise_cons.mpr ⟨hh.1,hh.2⟩⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow
    · exact (hlow.trans (hlive a List.mem_cons_self).le).trans (hh.1 r hr)

private theorem disjoint_ordered (rs : List Row) (hgood : ∀ r ∈ rs, r.Coherent)
    (hlive : ∀ r ∈ rs, r.interval.lower<r.interval.upper) (h : disjoint rs=true) :
    rs.Pairwise (fun a b => a.interval.upper≤b.interval.lower) := by
  cases rs with
  | nil => simp
  | cons a as =>
    have ha := hgood a List.mem_cons_self
    have hgt : ∀ r ∈ as, r.Coherent := fun r hr => hgood r (List.mem_cons_of_mem _ hr)
    have hlt : ∀ r ∈ as, r.interval.lower<r.interval.upper :=
      fun r hr => hlive r (List.mem_cons_of_mem _ hr)
    have hh := checked_chain as a.interval.upper a.upperKey ha.2 hgt hlt h
    exact List.pairwise_cons.mpr ⟨hh.1,hh.2⟩

private theorem sorted_perm (rows : List Row) :
    List.Perm
      (CatalanCore.Uniform.Content.BankShared.Check.sortFuel leLower rows.length rows) rows := by
  rw [CatalanCore.Uniform.Content.BankShared.Check.sortFuel_eq_mergeSort leLower rows.length rows (le_refl _)]
  exact List.mergeSort_perm rows leLower

private theorem partition_cons {α : Type} (lo cut hi : ℚ) (v : α)
    (rs : List (HeadCompile.Run α)) (hw : lo<cut) (hcut : cut≤hi)
    (h : HeadCompile.Run.Partition cut hi rs) :
    HeadCompile.Run.Partition lo hi (⟨lo,cut,v⟩::rs) := by
  refine ⟨?_,?_,?_⟩
  · exact List.pairwise_cons.mpr ⟨fun r hr => (h.bounds r hr).1,h.ordered⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨le_refl _,hw,hcut⟩
    · have hb := h.bounds r hr
      exact ⟨hw.le.trans hb.1,hb.2⟩
  · filter_upwards [h.covers,volume.ae_ne (cut:ℝ)] with x hx hne hwin
    by_cases hxc : x<(cut:ℝ)
    · exact ⟨⟨lo,cut,v⟩,List.mem_cons_self,⟨hwin.1,hxc⟩⟩
    · have hcx : (cut:ℝ)<x := lt_of_le_of_ne (le_of_not_gt hxc) (Ne.symm hne)
      obtain ⟨r,hr,har⟩ := hx ⟨hcx,hwin.2⟩
      exact ⟨r,List.mem_cons_of_mem _ hr,har⟩

private theorem fill_partition (right cursor : ℚ) (rightKey cursorKey : RootFraction)
    (hR : rightKey=RootFraction.ofRat right) (hC : cursorKey=RootFraction.ofRat cursor)
    (rs : List Row) (hgood : ∀ r ∈ rs, r.Coherent)
    (hbounds : ∀ r ∈ rs, cursor≤r.interval.lower ∧ r.interval.lower<r.interval.upper ∧ r.interval.upper≤right)
    (horder : rs.Pairwise (fun a b => a.interval.upper≤b.interval.lower)) :
    HeadCompile.Run.Partition cursor right (fill right rightKey cursor cursorKey rs) := by
  induction rs generalizing cursor cursorKey with
  | nil =>
    simpa only [fill,hR,hC,ofRat_lt,HeadCompile.single] using
      (HeadCompile.single_partition cursor right (⟨0,0⟩:Form))
  | cons a as ih =>
    have ha := hgood a List.mem_cons_self
    have hb := hbounds a List.mem_cons_self
    have hg : ∀ r ∈ as, r.Coherent := fun r hr => hgood r (List.mem_cons_of_mem _ hr)
    have ht : ∀ r ∈ as, a.interval.upper≤r.interval.lower ∧
        r.interval.lower<r.interval.upper ∧ r.interval.upper≤right := by
      intro r hr
      exact ⟨(List.pairwise_cons.mp horder).1 r hr,(hbounds r (List.mem_cons_of_mem _ hr)).2⟩
    have htail := ih a.interval.upper a.upperKey ha.2 hg ht (List.pairwise_cons.mp horder).2
    have hp : HeadCompile.Run.Partition a.interval.lower right
        (a.run::fill right rightKey a.interval.upper a.upperKey as) :=
      partition_cons a.interval.lower a.interval.upper right a.run.value _ hb.2.1 hb.2.2 htail
    by_cases hw : cursor<a.interval.lower
    · have hn : cursorKey.lt a.lowerKey=true := by
        rw [hC,ha.1]
        exact (ofRat_lt _ _).mpr hw
      simp only [fill,hn,ite_true]
      exact partition_cons cursor a.interval.lower right (⟨0,0⟩:Form) _ hw
        (hb.2.1.le.trans hb.2.2) hp
    · have hn : cursorKey.lt a.lowerKey=false := by
        cases hx : cursorKey.lt a.lowerKey with
        | false => rfl
        | true =>
          exfalso
          apply hw
          apply (ofRat_lt cursor a.interval.lower).mp
          simpa only [hC,ha.1] using hx
      have he : cursor=a.interval.lower := le_antisymm hb.1 (le_of_not_gt hw)
      simpa only [fill,hn,Bool.false_eq_true,ite_false,he] using hp

private noncomputable def rowsDensity (rs : List Row) (x : ℝ) : ℝ :=
  (rs.map (fun r => r.interval.density .direct x)).sum

private theorem rowDensity_active (r : Row) (x : ℝ) (h : r.run.Active x) :
    r.interval.density .direct x=formValue r.run.value x := by
  have hmem : x∈Ioo (r.interval.lower:ℝ) (r.interval.upper:ℝ) := h
  have hq : r.interval.lower<r.interval.upper := by exact_mod_cast hmem.1.trans hmem.2
  simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,hq,
    indicator_of_mem hmem,Row.run,formValue]

private theorem rowDensity_zero_before (r : Row) (x : ℝ) (h : x≤(r.interval.lower:ℝ)) :
    r.interval.density .direct x=0 := by
  have hn : x∉Ioo (r.interval.lower:ℝ) (r.interval.upper:ℝ) :=
    fun hx => (not_lt_of_ge h) hx.1
  by_cases hq : r.interval.lower<r.interval.upper <;>
    simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,hq,indicator_of_notMem hn]

private theorem rowDensity_zero_after (r : Row) (x : ℝ) (h : (r.interval.upper:ℝ)≤x) :
    r.interval.density .direct x=0 := by
  have hn : x∉Ioo (r.interval.lower:ℝ) (r.interval.upper:ℝ) :=
    fun hx => (not_lt_of_ge h) hx.2
  by_cases hq : r.interval.lower<r.interval.upper <;>
    simp [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,hq,indicator_of_notMem hn]

private theorem rowsDensity_zero_before (rs : List Row) (x : ℝ)
    (h : ∀ r ∈ rs, x≤(r.interval.lower:ℝ)) : rowsDensity rs x=0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  exact rowDensity_zero_before r x (h r hr)

private theorem fill_sound (right cursor : ℚ) (rightKey cursorKey : RootFraction)
    (hR : rightKey=RootFraction.ofRat right) (hC : cursorKey=RootFraction.ofRat cursor)
    (rs : List Row) (hgood : ∀ r ∈ rs, r.Coherent)
    (hbounds : ∀ r ∈ rs, cursor≤r.interval.lower ∧ r.interval.lower<r.interval.upper ∧ r.interval.upper≤right)
    (horder : rs.Pairwise (fun a b => a.interval.upper≤b.interval.lower))
    (r : HeadCompile.Run Form) (hr : r∈fill right rightKey cursor cursorKey rs)
    (x : ℝ) (hx : r.Active x) : formValue r.value x=rowsDensity rs x := by
  induction rs generalizing cursor cursorKey r with
  | nil =>
    simp only [fill] at hr
    split at hr
    · simp only [List.mem_singleton] at hr
      subst r
      simp [rowsDensity,formValue]
    · simp at hr
  | cons a as ih =>
    have ha := hgood a List.mem_cons_self
    have hb := hbounds a List.mem_cons_self
    have hg : ∀ r ∈ as, r.Coherent := fun r hr => hgood r (List.mem_cons_of_mem _ hr)
    have ht : ∀ r ∈ as, a.interval.upper≤r.interval.lower ∧
        r.interval.lower<r.interval.upper ∧ r.interval.upper≤right := by
      intro r hr
      exact ⟨(List.pairwise_cons.mp horder).1 r hr,(hbounds r (List.mem_cons_of_mem _ hr)).2⟩
    have ho := (List.pairwise_cons.mp horder).2
    have hp := fill_partition right a.interval.upper rightKey a.upperKey hR ha.2 as hg ht ho
    have hbase : ∀ q ∈ a.run::fill right rightKey a.interval.upper a.upperKey as,
        q.Active x → formValue q.value x=rowsDensity (a::as) x := by
      intro q hq hqx
      rcases List.mem_cons.mp hq with rfl | hq
      · have hval := rowDensity_active a x hqx
        have hz : rowsDensity as x=0 := by
          apply rowsDensity_zero_before
          intro b hb'
          have hab : a.interval.upper≤b.interval.lower := (List.pairwise_cons.mp horder).1 b hb'
          exact hqx.2.le.trans (Rat.cast_le.mpr hab)
        change formValue a.run.value x=a.interval.density .direct x+rowsDensity as x
        rw [hval,hz,add_zero]
      · have hwin := hp.active q hq x hqx
        have hz := rowDensity_zero_after a x hwin.1.le
        have hv := ih a.interval.upper a.upperKey ha.2 hg ht ho q hq hqx
        change formValue q.value x=a.interval.density .direct x+rowsDensity as x
        rw [hz,zero_add]
        exact hv
    by_cases hn : cursorKey.lt a.lowerKey=true
    · simp only [fill,if_pos hn] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have hz : rowsDensity (a::as) x=0 := by
          apply rowsDensity_zero_before
          intro b hb'
          rcases List.mem_cons.mp hb' with rfl | hb'
          · exact hx.2.le
          · have hab : a.interval.upper≤b.interval.lower := (List.pairwise_cons.mp horder).1 b hb'
            exact hx.2.le.trans (Rat.cast_le.mpr (hb.2.1.le.trans hab))
        simp [formValue,hz]
      · exact hbase r hr hx
    · simp only [fill,if_neg hn] at hr
      exact hbase r hr hx

private def Correct (E : GExpr) (env : List ℤ) (lo hi : ℚ)
    (rs : List (HeadCompile.Run Form)) : Prop :=
  HeadCompile.Run.Partition lo hi rs ∧
    ∀ᵐ x : ℝ, ∀ r ∈ rs, r.Active x → formValue r.value x=E.contAt env x

end GExpr.ChartCompile

namespace GExpr.ChartEvents

private noncomputable def eventValue (D : ℕ) (e : Event) (x : ℝ) : ℝ :=
  if (e.point:ℝ)<x then formValue (e.form D) x else 0

private noncomputable def eventsValue (D : ℕ) (es : List Event) (x : ℝ) : ℝ :=
  (es.map (fun e => eventValue D e x)).sum

private theorem payload_add (D : ℕ) (u v a b : ℤ) (x : ℝ) :
    formValue (payload D (u+a) (v+b)) x =
      formValue (payload D u v) x + formValue (payload D a b) x := by
  simp only [payload,formValue,Int.cast_add,add_div,Rat.cast_add]
  ring

private theorem payload_neg (D : ℕ) (u v : ℤ) (x : ℝ) :
    formValue (payload D (-u) (-v)) x = -formValue (payload D u v) x := by
  simp only [payload,formValue,Int.cast_neg,neg_div,Rat.cast_neg]
  ring

private theorem eventsValue_zero_before (D : ℕ) (es : List Event) (x : ℝ)
    (h : ∀ e ∈ es, x≤(e.point:ℝ)) : eventsValue D es x=0 := by
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  exact if_neg (not_lt_of_ge (h e he))

private theorem paired_event_value (D : ℕ) (l r : ℚ)
    (u v : ℤ) (x : ℝ) (hlr : l<r) (hne : x≠(r:ℝ)) :
    eventValue D ⟨l,RootFraction.ofRat l,u,v,rfl⟩ x + eventValue D ⟨r,RootFraction.ofRat r,-u,-v,rfl⟩ x =
      if (l:ℝ)<x ∧ x<(r:ℝ) then formValue (payload D u v) x else 0 := by
  by_cases hl : (l:ℝ)<x
  · by_cases hr : (r:ℝ)<x
    · have hn : ¬ ((l:ℝ)<x ∧ x<(r:ℝ)) := fun h => (not_lt_of_ge hr.le) h.2
      simp only [eventValue,if_pos hl,if_pos hr,if_neg hn]
      change formValue (payload D u v) x + formValue (payload D (-u) (-v)) x = 0
      rw [payload_neg]
      ring
    · have hxr : x<(r:ℝ) := lt_of_le_of_ne (le_of_not_gt hr) hne
      have hw : (l:ℝ)<x ∧ x<(r:ℝ) := ⟨hl,hxr⟩
      simp only [eventValue,if_pos hl,if_neg hr,if_pos hw,add_zero]
      rfl
  · have hr : ¬(r:ℝ)<x := by
      intro h
      exact hl ((Rat.cast_lt.mpr hlr).trans h)
    simp [eventValue,hl,hr]

private def denominatorFrom (D : ℕ) (rs : List GExpr.ChartCompile.Row) : ℕ :=
  rs.foldl (fun D r => Nat.lcm (Nat.lcm D r.interval.intercept.den) r.interval.slope.den) D

private theorem denominatorFrom_multiple (D : ℕ) (rs : List GExpr.ChartCompile.Row) :
    D ∣ denominatorFrom D rs := by
  induction rs generalizing D with
  | nil => exact dvd_refl D
  | cons r rs ih =>
    exact ((Nat.dvd_lcm_left D r.interval.intercept.den).trans
      (Nat.dvd_lcm_left _ r.interval.slope.den)).trans (ih _)

private theorem denominatorFrom_positive (D : ℕ) (hD : 0<D)
    (rs : List GExpr.ChartCompile.Row) : 0<denominatorFrom D rs := by
  induction rs generalizing D with
  | nil => exact hD
  | cons r rs ih =>
    exact ih _ (Nat.lcm_pos (Nat.lcm_pos hD r.interval.intercept.den_pos) r.interval.slope.den_pos)

private theorem denominatorFrom_mem (D : ℕ) (rs : List GExpr.ChartCompile.Row) :
    ∀ r ∈ rs, r.interval.intercept.den ∣ denominatorFrom D rs ∧
      r.interval.slope.den ∣ denominatorFrom D rs := by
  induction rs generalizing D with
  | nil => simp
  | cons a rs ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hm := denominatorFrom_multiple
        (Nat.lcm (Nat.lcm D r.interval.intercept.den) r.interval.slope.den) rs
      exact ⟨((Nat.dvd_lcm_right D r.interval.intercept.den).trans
        (Nat.dvd_lcm_left _ r.interval.slope.den)).trans hm,
        (Nat.dvd_lcm_right _ r.interval.slope.den).trans hm⟩
    · exact ih _ r hr

private theorem scaled_coefficient (q : ℚ) (D : ℕ) (hD : 0<D) (hd : q.den ∣ D) :
    ((q.num * (D/q.den : ℕ) : ℤ):ℚ)/(D:ℚ)=q := by
  have hmul : ((D/q.den : ℕ):ℚ)*(q.den:ℚ)=(D:ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hDn : (D:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hqn : (q.den:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt q.den_pos)
  calc
    ((q.num * (D/q.den : ℕ) : ℤ):ℚ)/(D:ℚ) = (q.num:ℚ)/(q.den:ℚ) := by
      rw [Int.cast_mul,Int.cast_natCast]
      apply (div_eq_div_iff hDn hqn).mpr
      rw [mul_assoc,hmul]
    _ = q := Rat.num_div_den q

private theorem leEvent_iff (a b : Event) : leEvent a b=true ↔ a.point≤b.point := by
  by_cases h : a.point≤b.point
  · have hn : (RootFraction.ofRat b.point).lt (RootFraction.ofRat a.point)=false := by
      cases hk : (RootFraction.ofRat b.point).lt (RootFraction.ofRat a.point) with
      | false => rfl
      | true => exact False.elim ((not_lt_of_ge h) ((GExpr.ChartCompile.ofRat_lt _ _).mp hk))
    simp only [leEvent,a.key_coherent,b.key_coherent,hn,Bool.not_false,Bool.true_eq,h]
  · have ht := (GExpr.ChartCompile.ofRat_lt b.point a.point).mpr (lt_of_not_ge h)
    simp only [leEvent,a.key_coherent,b.key_coherent,ht,Bool.not_true,Bool.false_eq_true,h]

private theorem sorted_events (es : List Event) :
    (CatalanCore.Uniform.Content.BankShared.Check.sortFuel leEvent es.length es).Pairwise
      (fun a b => a.point≤b.point) := by
  rw [CatalanCore.Uniform.Content.BankShared.Check.sortFuel_eq_mergeSort leEvent es.length es (le_refl _)]
  have hp := List.pairwise_mergeSort (le:=leEvent)
    (fun a b c hab hbc => (leEvent_iff a c).mpr ((leEvent_iff a b).mp hab |>.trans ((leEvent_iff b c).mp hbc)))
    (by
      intro a b
      rcases le_total a.point b.point with h | h
      · simp only [(leEvent_iff a b).mpr h,Bool.true_or]
      · simp only [(leEvent_iff b a).mpr h,Bool.or_true]) es
  exact hp.imp (fun {a b} h => (leEvent_iff a b).mp h)

private theorem sweep_partition (D : ℕ) (right cursor : ℚ)
    (rightKey cursorKey : RootFraction)
    (hR : rightKey=RootFraction.ofRat right) (hC : cursorKey=RootFraction.ofRat cursor)
    (u v : ℤ) (es : List Event)
    (hgood : ∀ e ∈ es, e.key=RootFraction.ofRat e.point)
    (hb : ∀ e ∈ es, cursor≤e.point ∧ e.point≤right)
    (ho : es.Pairwise (fun a b => a.point≤b.point)) :
    HeadCompile.Run.Partition cursor right (sweep D right rightKey cursor cursorKey u v es) := by
  induction es generalizing cursor cursorKey u v with
  | nil =>
    simpa only [sweep,hR,hC,GExpr.ChartCompile.ofRat_lt,HeadCompile.single] using
      HeadCompile.single_partition cursor right (payload D u v)
  | cons e es ih =>
    have he := hgood e List.mem_cons_self
    have hb0 := hb e List.mem_cons_self
    have hg : ∀ a ∈ es, a.key=RootFraction.ofRat a.point :=
      fun a ha => hgood a (List.mem_cons_of_mem _ ha)
    have ht : ∀ a ∈ es, e.point≤a.point ∧ a.point≤right := by
      intro a ha
      exact ⟨(List.pairwise_cons.mp ho).1 a ha,(hb a (List.mem_cons_of_mem _ ha)).2⟩
    have hp := ih e.point e.key he (u+e.du) (v+e.dv) hg ht (List.pairwise_cons.mp ho).2
    by_cases hce : cursor<e.point
    · have hk : cursorKey.lt e.key=true := by
        rw [hC,he]
        exact (GExpr.ChartCompile.ofRat_lt _ _).mpr hce
      simp only [sweep,if_pos hk]
      exact GExpr.ChartCompile.partition_cons cursor e.point right (payload D u v) _ hce hb0.2 hp
    · have hk : cursorKey.lt e.key=false := by
        cases hk0 : cursorKey.lt e.key with
        | false => rfl
        | true =>
          exfalso
          apply hce
          apply (GExpr.ChartCompile.ofRat_lt cursor e.point).mp
          simpa only [hC,he] using hk0
      have hc : cursor=e.point := le_antisymm hb0.1 (le_of_not_gt hce)
      simpa only [sweep,hk,Bool.false_eq_true,ite_false,hc] using hp

private theorem sweep_sound (D : ℕ) (right cursor : ℚ)
    (rightKey cursorKey : RootFraction)
    (hR : rightKey=RootFraction.ofRat right) (hC : cursorKey=RootFraction.ofRat cursor)
    (u v : ℤ) (es : List Event)
    (hgood : ∀ e ∈ es, e.key=RootFraction.ofRat e.point)
    (hb : ∀ e ∈ es, cursor≤e.point ∧ e.point≤right)
    (ho : es.Pairwise (fun a b => a.point≤b.point))
    (r : HeadCompile.Run Form) (hr : r∈sweep D right rightKey cursor cursorKey u v es)
    (x : ℝ) (hx : r.Active x) :
    formValue r.value x=formValue (payload D u v) x+eventsValue D es x := by
  induction es generalizing cursor cursorKey u v r with
  | nil =>
    simp only [sweep] at hr
    split at hr
    · simp only [List.mem_singleton] at hr
      subst r
      simp [eventsValue]
    · simp at hr
  | cons e es ih =>
    have he := hgood e List.mem_cons_self
    have hb0 := hb e List.mem_cons_self
    have hg : ∀ a ∈ es, a.key=RootFraction.ofRat a.point :=
      fun a ha => hgood a (List.mem_cons_of_mem _ ha)
    have ht : ∀ a ∈ es, e.point≤a.point ∧ a.point≤right := by
      intro a ha
      exact ⟨(List.pairwise_cons.mp ho).1 a ha,(hb a (List.mem_cons_of_mem _ ha)).2⟩
    have hot := (List.pairwise_cons.mp ho).2
    have hp := sweep_partition D right e.point rightKey e.key hR he (u+e.du) (v+e.dv) es hg ht hot
    have htail : ∀ r ∈ sweep D right rightKey e.point e.key (u+e.du) (v+e.dv) es,
        r.Active x → formValue r.value x=formValue (payload D u v) x+eventsValue D (e::es) x := by
      intro a ha hax
      have hwin := hp.active a ha x hax
      have hv := ih e.point e.key he (u+e.du) (v+e.dv) hg ht hot a ha hax
      have hc : formValue (payload D (u+e.du) (v+e.dv)) x =
          formValue (payload D u v) x+formValue (e.form D) x := payload_add D u v e.du e.dv x
      rw [hc] at hv
      simpa only [eventsValue,List.map_cons,List.sum_cons,eventValue,if_pos hwin.1,
        add_assoc] using hv
    by_cases hk : cursorKey.lt e.key=true
    · simp only [sweep,if_pos hk] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have hz : eventsValue D (e::es) x=0 := by
          apply eventsValue_zero_before
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hx.2.le
          · exact hx.2.le.trans (Rat.cast_le.mpr ((List.pairwise_cons.mp ho).1 a ha))
        simp only [hz,add_zero]
      · exact htail r hr hx
    · simp only [sweep,if_neg hk] at hr
      exact htail r hr hx

private theorem events_bounds (D : ℕ) (rs : List GExpr.ChartCompile.Row)
    (hgood : ∀ r ∈ rs, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
      r.upperKey=RootFraction.ofRat r.interval.upper)
    (lo hi : ℚ) (hb : ∀ r ∈ rs, lo≤r.interval.lower ∧
      r.interval.lower<r.interval.upper ∧ r.interval.upper≤hi) :
    ∀ e ∈ events D rs hgood, lo≤e.point ∧ e.point≤hi := by
  induction rs with
  | nil => simp [events]
  | cons r rs ih =>
    intro e he
    have hr := hb r List.mem_cons_self
    simp only [events,List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact ⟨hr.1,hr.2.1.le.trans hr.2.2⟩
    · exact ⟨hr.1.trans hr.2.1.le,hr.2.2⟩
    · exact ih (fun a ha => hgood a (List.mem_cons_of_mem _ ha))
        (fun a ha => hb a (List.mem_cons_of_mem _ ha)) e he

private theorem events_density (D : ℕ) (hD : 0<D) (rs : List GExpr.ChartCompile.Row)
    (hgood : ∀ r ∈ rs, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
      r.upperKey=RootFraction.ofRat r.interval.upper)
    (hd : ∀ r ∈ rs, r.interval.intercept.den ∣ D ∧ r.interval.slope.den ∣ D)
    (hlive : ∀ r ∈ rs, r.interval.lower<r.interval.upper) :
    (fun x => eventsValue D (events D rs hgood) x) =ᵐ[volume]
      (fun x => GExpr.ChartCompile.rowsDensity rs x) := by
  induction rs with
  | nil => exact Filter.Eventually.of_forall (by intro x; simp [events,eventsValue,GExpr.ChartCompile.rowsDensity])
  | cons r rs ih =>
    have ht := ih (fun a ha => hgood a (List.mem_cons_of_mem _ ha))
      (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hlive a (List.mem_cons_of_mem _ ha))
    filter_upwards [ht,volume.ae_ne (r.interval.upper:ℝ)] with x hx hne
    let u := r.interval.intercept.num * (D/r.interval.intercept.den : ℕ)
    let v := r.interval.slope.num * (D/r.interval.slope.den : ℕ)
    have hu : (u:ℚ)/(D:ℚ)=r.interval.intercept := scaled_coefficient _ D hD (hd r List.mem_cons_self).1
    have hv : (v:ℚ)/(D:ℚ)=r.interval.slope := scaled_coefficient _ D hD (hd r List.mem_cons_self).2
    have hk := hgood r List.mem_cons_self
    have hpair := paired_event_value D r.interval.lower r.interval.upper u v x
      (hlive r List.mem_cons_self) hne
    have he : eventValue D ⟨r.interval.lower,r.lowerKey,u,v,hk.1⟩ x +
        eventValue D ⟨r.interval.upper,r.upperKey,-u,-v,hk.2⟩ x =
        r.interval.density .direct x := by
      have hpair' : eventValue D ⟨r.interval.lower,r.lowerKey,u,v,hk.1⟩ x +
          eventValue D ⟨r.interval.upper,r.upperKey,-u,-v,hk.2⟩ x =
          if (r.interval.lower:ℝ)<x ∧ x<(r.interval.upper:ℝ) then
            formValue (payload D u v) x else 0 := hpair
      rw [hpair']
      simp only [GuardedAffineInterval.density,GuardedCoordinate.physicalWindow,
        if_pos (hlive r List.mem_cons_self),Set.indicator,Set.mem_Ioo,payload,formValue,hu,hv]
    change eventValue D ⟨r.interval.lower,r.lowerKey,u,v,hk.1⟩ x +
      (eventValue D ⟨r.interval.upper,r.upperKey,-u,-v,hk.2⟩ x +
        eventsValue D (events D rs _) x) =
      r.interval.density .direct x + GExpr.ChartCompile.rowsDensity rs x
    rw [← add_assoc,he,hx]

private theorem chart_correct (lo hi : ℚ) (rows : List GExpr.ChartCompile.Row)
    (hgood : ∀ r ∈ rows, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
      r.upperKey=RootFraction.ofRat r.interval.upper)
    (hb : ∀ r ∈ rows, lo≤r.interval.lower ∧
      r.interval.lower<r.interval.upper ∧ r.interval.upper≤hi) :
    HeadCompile.Run.Partition lo hi (chart lo hi rows hgood) ∧
      ∀ᵐ x : ℝ, ∀ r ∈ chart lo hi rows hgood, r.Active x →
        formValue r.value x=GExpr.ChartCompile.rowsDensity rows x := by
  let D := denominator rows
  let es := events D rows hgood
  let sorted := CatalanCore.Uniform.Content.BankShared.Check.sortFuel leEvent es.length es
  have hD : 0<D := denominatorFrom_positive 1 (by decide) rows
  have hd : ∀ r ∈ rows, r.interval.intercept.den ∣ D ∧ r.interval.slope.den ∣ D :=
    denominatorFrom_mem 1 rows
  have hperm : List.Perm sorted es := by
    dsimp only [sorted]
    rw [CatalanCore.Uniform.Content.BankShared.Check.sortFuel_eq_mergeSort leEvent es.length es (le_refl _)]
    exact List.mergeSort_perm es leEvent
  have hcoherent : ∀ e ∈ sorted, e.key=RootFraction.ofRat e.point := fun e _ => e.key_coherent
  have hb' : ∀ e ∈ sorted, lo≤e.point ∧ e.point≤hi :=
    fun e he => events_bounds D rows hgood lo hi hb e (hperm.mem_iff.mp he)
  have ho := sorted_events es
  have hp := sweep_partition D hi lo (RootFraction.ofRat hi) (RootFraction.ofRat lo)
    rfl rfl 0 0 sorted hcoherent hb' ho
  refine ⟨hp,?_⟩
  have he := events_density D hD rows hgood hd (fun r hr => (hb r hr).2.1)
  filter_upwards [he] with x hx r hr hactive
  have hs : eventsValue D sorted x=eventsValue D es x :=
    (hperm.map (fun e => eventValue D e x)).sum_eq
  have hv := sweep_sound D hi lo (RootFraction.ofRat hi) (RootFraction.ofRat lo)
    rfl rfl 0 0 sorted hcoherent hb' ho r hr x hactive
  have hz : formValue (payload D 0 0) x=0 := by simp [payload,formValue]
  rw [hz,zero_add] at hv
  exact hv.trans (hs.trans hx)

end GExpr.ChartEvents

namespace GExpr.ChartCompile

private theorem block_correct (E : GExpr) (env : List ℤ) (lo hi : ℚ)
    (out : List (HeadCompile.Run Form)) (h : block? lo hi E=some out) : Correct E env lo hi out := by
  cases hc : GExpr.SparseCompile.collect 1 E [] with
  | none => simp [block?,hc] at h
  | some items =>
    let intervals := guardedAffineEmit lo hi (items.map GExpr.SparseCompile.Item.head)
    let rows := intervals.map Row.ofInterval
    let sorted := CatalanCore.Uniform.Content.BankShared.Check.sortFuel leLower rows.length rows
    have hgoodRows : ∀ r ∈ rows, r.lowerKey=RootFraction.ofRat r.interval.lower ∧
        r.upperKey=RootFraction.ofRat r.interval.upper := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact ⟨rfl,rfl⟩
    have hbRows : ∀ r ∈ rows, lo≤r.interval.lower ∧
        r.interval.lower<r.interval.upper ∧ r.interval.upper≤hi := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact guardedAffineEmit_bounds lo hi _ ha
    have he := GExpr.SparseCompile.packet_emission_ae (⟨items,0⟩:GExpr.SparseCompile.Packet) lo hi
    have hf : (fun x => GExpr.SparseCompile.itemsValue items x)=(fun x => E.contAt env x) := by
      funext x
      simpa [GExpr.SparseCompile.itemsValue] using GExpr.SparseCompile.collect_value E 1 [] items env x hc
    change (fun x => GExpr.SparseCompile.itemsValue items x)=ᵐ[volume.restrict (Ioo (lo:ℝ) (hi:ℝ))]
      guardedAffineDensity .direct intervals at he
    rw [hf] at he
    have hden : ∀ x : ℝ, rowsDensity rows x=guardedAffineDensity .direct intervals x := by
      intro x
      simp only [rowsDensity,rows,List.map_map,Row.ofInterval,Function.comp_def,guardedAffineDensity]
    have finish (rs : List (HeadCompile.Run Form)) (hp : HeadCompile.Run.Partition lo hi rs)
        (hv : ∀ᵐ x : ℝ, ∀ r ∈ rs, r.Active x → formValue r.value x=rowsDensity rows x) :
        Correct E env lo hi rs := by
      refine ⟨hp,?_⟩
      filter_upwards [hv,(ae_restrict_iff' measurableSet_Ioo).mp he] with x hx hs r hr hact
      exact (hx r hr hact).trans ((hden x).trans (hs (hp.active r hr x hact)).symm)
    simp only [block?,hc,Option.bind_eq_bind,Option.bind_some] at h
    change (if disjoint sorted then some (fill hi (RootFraction.ofRat hi) lo (RootFraction.ofRat lo) sorted)
      else some (GExpr.ChartEvents.chart lo hi rows hgoodRows))=some out at h
    by_cases hd : disjoint sorted=true
    · have hout : fill hi (RootFraction.ofRat hi) lo (RootFraction.ofRat lo) sorted=out := by
        simpa only [if_pos hd,Option.some.injEq] using h
      have hperm : List.Perm sorted rows := sorted_perm rows
      have hgood : ∀ r ∈ sorted, r.Coherent := fun r hr => hgoodRows r (hperm.mem_iff.mp hr)
      have hb : ∀ r ∈ sorted, lo≤r.interval.lower ∧
          r.interval.lower<r.interval.upper ∧ r.interval.upper≤hi :=
        fun r hr => hbRows r (hperm.mem_iff.mp hr)
      have ho := disjoint_ordered sorted hgood (fun r hr => (hb r hr).2.1) hd
      have hp := fill_partition hi lo (RootFraction.ofRat hi) (RootFraction.ofRat lo)
        rfl rfl sorted hgood hb ho
      rw [← hout]
      apply finish _ hp
      exact Filter.Eventually.of_forall (by
        intro x r hr hx
        have hs : rowsDensity sorted x=rowsDensity rows x := by
          simpa only [rowsDensity] using
            (hperm.map (fun r : Row => r.interval.density .direct x)).sum_eq
        exact (fill_sound hi lo (RootFraction.ofRat hi) (RootFraction.ofRat lo)
          rfl rfl sorted hgood hb ho r hr x hx).trans hs)
    · have hout : GExpr.ChartEvents.chart lo hi rows hgoodRows=out := by
        simpa only [if_neg hd,Option.some.injEq] using h
      rw [← hout]
      have hp := GExpr.ChartEvents.chart_correct lo hi rows hgoodRows hbRows
      exact finish _ hp.1 hp.2

private theorem chosen_block_correct (E : GExpr) (env : List ℤ) (lo hi : ℚ) (skip : Bool)
    (out : List (HeadCompile.Run Form)) (h : (if skip then none else block? lo hi E)=some out) :
    Correct E env lo hi out := by
  cases skip with
  | false =>
    apply block_correct E env lo hi out
    simpa using h
  | true => simp at h

private theorem reference_correct (E : GExpr) (env : List ℤ) (lo hi : ℚ) (hlo : 0<lo) :
    Correct E env lo hi (HeadCompile.Kernel.compileAt env lo hi E) := by
  refine ⟨?_,Filter.Eventually.of_forall ?_⟩
  · rw [HeadCompile.Kernel.compileAt_eq]
    exact HeadCompile.compileAt_partition E env lo hi hlo
  · intro x r hr hx
    rw [HeadCompile.Kernel.compileAt_eq] at hr
    exact HeadCompile.compileAt_sound E env lo hi hlo r hr x hx

private theorem correct_congr (A B : GExpr) (env : List ℤ) (lo hi : ℚ)
    (rs : List (HeadCompile.Run Form)) (h : Correct A env lo hi rs)
    (he : ∀ x : ℝ, A.contAt env x=B.contAt env x) : Correct B env lo hi rs := by
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with x hx r hr hact
  exact (hx r hr hact).trans (he x)

private theorem add_correct (A B : GExpr) (env : List ℤ) (lo hi : ℚ)
    (as bs : List (HeadCompile.Run Form)) (ha : Correct A env lo hi as) (hb : Correct B env lo hi bs) :
    Correct (.add A B) env lo hi (HeadCompile.Run.overlay GuardedDensity.addForms as bs) := by
  refine ⟨HeadCompile.Run.partition_overlay _ lo hi as bs ha.1 hb.1,?_⟩
  filter_upwards [ha.2,hb.2] with x hax hbx r hr hx
  obtain ⟨a,ha',b,hb',hr⟩ := HeadCompile.Run.overlay_sound GuardedDensity.addForms as bs r hr
  have hv := HeadCompile.Run.overlap_active GuardedDensity.addForms a b r hr x hx
  change formValue r.value x=A.contAt env x+B.contAt env x
  rw [hv.2.2,formValue_add,hax a ha' hv.1,hbx b hb' hv.2.1]

private theorem scale_correct (c : ℚ) (A : GExpr) (env : List ℤ) (lo hi : ℚ)
    (as : List (HeadCompile.Run Form)) (ha : Correct A env lo hi as) :
    Correct (.scale c A) env lo hi (as.map (HeadCompile.Run.map (GuardedDensity.scaleForm c))) := by
  refine ⟨HeadCompile.Run.partition_map _ lo hi as ha.1,?_⟩
  filter_upwards [ha.2] with x hax r hr hx
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hr
  simpa only [HeadCompile.Run.map,GExpr.contAt] using (formValue_scale c a.value x).trans
    (congrArg (fun v : ℝ => (c:ℝ)*v) (hax a ha' hx))

private theorem extrema_correct (isMin : Bool) (A B : GExpr) (env : List ℤ) (lo hi : ℚ)
    (as bs : List (HeadCompile.Run Form)) (ha : Correct A env lo hi as) (hb : Correct B env lo hi bs) :
    Correct (if isMin then .min A B else .max A B) env lo hi (HeadCompile.extrema isMin as bs) := by
  refine ⟨HeadCompile.extrema_partition isMin lo hi as bs ha.1 hb.1,?_⟩
  filter_upwards [ha.2,hb.2] with x hax hbx r hr hx
  have he := HeadCompile.extrema_sound isMin as bs (A.contAt env x) (B.contAt env x) x hax hbx r hr hx
  cases isMin <;> simpa only [GExpr.contAt,Bool.false_eq_true,ite_false,ite_true] using he

private theorem fold_correct (body : GExpr) (env : List ℤ) (lo hi : ℚ) (order : List ℤ)
    (parts : ℤ → List (HeadCompile.Run Form))
    (hparts : ∀ i ∈ order, Correct body (i::env) lo hi (parts i)) :
    Correct (.labels order body) env lo hi
      (order.foldl (fun acc i => HeadCompile.Run.overlay GuardedDensity.addForms acc (parts i))
        (HeadCompile.single lo hi ⟨0,0⟩)) := by
  refine ⟨HeadCompile.Run.partition_fold GuardedDensity.addForms lo hi parts order _
    (HeadCompile.single_partition lo hi (⟨0,0⟩:Form)) (fun i hi => (hparts i hi).1),?_⟩
  have hall := HeadCompile.Run.eventually_all_mem order
    (fun i x => ∀ r ∈ parts i, r.Active x → formValue r.value x=body.contAt (i::env) x)
    (fun i hi => (hparts i hi).2)
  filter_upwards [hall] with x hx r hr hact
  have hz : ∀ a ∈ HeadCompile.single lo hi (⟨0,0⟩:Form),
      a.Active x → formValue a.value x=0 := by
    intro a ha hax
    rw [HeadCompile.single_value _ _ _ a ha]
    simp [formValue]
  simpa only [GExpr.contAt,zero_add] using HeadCompile.foldForms_sound parts order
    (fun i => body.contAt (i::env) x) _ 0 x hz hx r hr hact

private theorem guard_partition (env : List ℤ) (lo hi : ℚ) (g : Guard) (hlo : 0<lo) :
    HeadCompile.Run.Partition lo hi (HeadCompile.Kernel.guardRuns env lo hi g) := by
  rw [HeadCompile.Kernel.guardRuns_eq]
  exact HeadCompile.guardRuns_partition env lo hi g hlo

private theorem bounds_partition (env : List ℤ) (lo hi : ℚ) (l u : IExpr) (hlo : 0<lo) :
    HeadCompile.Run.Partition lo hi (GExpr.SharedBounds.bounds env lo hi l u) := by
  rw [GExpr.SharedBounds.bounds_eq]
  apply HeadCompile.Run.partition_overlay Prod.mk
  · rw [HeadCompile.Kernel.integerRuns_eq]
    exact HeadCompile.integerRuns_partition env lo hi l hlo
  · rw [HeadCompile.Kernel.integerRuns_eq]
    exact HeadCompile.integerRuns_partition env lo hi u hlo

private theorem choose_correct (g : Guard) (A B : GExpr) (env : List ℤ) (lo hi : ℚ)
    (hlo : 0<lo) (parts : HeadCompile.Run Bool → List (HeadCompile.Run Form))
    (hparts : ∀ p ∈ HeadCompile.Kernel.guardRuns env lo hi g,
      Correct (if p.value then A else B) env p.lower p.upper (parts p)) :
    Correct (.choose g A B) env lo hi ((HeadCompile.Kernel.guardRuns env lo hi g).flatMap parts) := by
  refine ⟨HeadCompile.Run.partition_refine lo hi _ parts (guard_partition env lo hi g hlo)
    (fun p hp => (hparts p hp).1),?_⟩
  have hall := HeadCompile.Run.eventually_all_mem (HeadCompile.Kernel.guardRuns env lo hi g)
    (fun p x => ∀ r ∈ parts p, r.Active x → formValue r.value x=(if p.value then A else B).contAt env x)
    (fun p hp => (hparts p hp).2)
  filter_upwards [hall] with x hx r hr hact
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  have hwin := (hparts p hp).1.active r hr x hact
  have hp' : p∈HeadCompile.guardRuns env lo hi g := by
    simpa only [HeadCompile.Kernel.guardRuns_eq] using hp
  have hg := HeadCompile.guardRuns_sound env lo hi g hlo p hp' x hwin
  have hv := hx p hp r hr hact
  cases hvp : p.value with
  | false =>
    have hn : ¬g.cont env x := by
      intro hh
      have ht := hg.mpr hh
      simp [hvp] at ht
    simpa only [hvp,Bool.false_eq_true,ite_false,GExpr.contAt,if_neg hn] using hv
  | true =>
    have hy := hg.mp hvp
    simpa only [hvp,ite_true,GExpr.contAt,if_pos hy] using hv

private theorem sum_correct (l u : IExpr) (body : GExpr) (env : List ℤ) (lo hi : ℚ)
    (hlo : 0<lo) (parts : HeadCompile.Run (ℤ × ℤ) → List (HeadCompile.Run Form))
    (hparts : ∀ p ∈ GExpr.SharedBounds.bounds env lo hi l u,
      Correct (.labels (GExpr.indices p.value.1 p.value.2) body) env p.lower p.upper (parts p)) :
    Correct (.sum l u body) env lo hi ((GExpr.SharedBounds.bounds env lo hi l u).flatMap parts) := by
  refine ⟨HeadCompile.Run.partition_refine lo hi _ parts (bounds_partition env lo hi l u hlo)
    (fun p hp => (hparts p hp).1),?_⟩
  have hall := HeadCompile.Run.eventually_all_mem (GExpr.SharedBounds.bounds env lo hi l u)
    (fun p x => ∀ r ∈ parts p, r.Active x →
      formValue r.value x=(GExpr.labels (GExpr.indices p.value.1 p.value.2) body).contAt env x)
    (fun p hp => (hparts p hp).2)
  filter_upwards [hall] with x hx r hr hact
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  have hwin := (hparts p hp).1.active r hr x hact
  have hp' : p∈HeadCompile.Run.overlay Prod.mk (HeadCompile.Kernel.integerRuns env lo hi l)
      (HeadCompile.Kernel.integerRuns env lo hi u) := by
    simpa only [GExpr.SharedBounds.bounds_eq] using hp
  obtain ⟨a,ha,b,hb,hpab⟩ := HeadCompile.Run.overlay_sound Prod.mk _ _ p hp'
  have hv := HeadCompile.Run.overlap_active Prod.mk a b p hpab x hwin
  have hl : p.value.1=l.cont env x := by
    rw [hv.2.2]
    exact HeadCompile.integerRuns_sound env lo hi l hlo a
      (by simpa only [HeadCompile.Kernel.integerRuns_eq] using ha) x hv.1
  have hu : p.value.2=u.cont env x := by
    rw [hv.2.2]
    exact HeadCompile.integerRuns_sound env lo hi u hlo b
      (by simpa only [HeadCompile.Kernel.integerRuns_eq] using hb) x hv.2.1
  simpa only [GExpr.contAt,hl,hu] using hx p hp r hr hact

private theorem compileAt_correct (E : GExpr) (skip : Bool) (env : List ℤ) (lo hi : ℚ)
    (hlo : 0<lo) : Correct E env lo hi (compileAt skip env lo hi E) := by
  induction E generalizing skip env lo hi with
  | affine a b off =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.affine a b off) env lo hi skip rows hc
    · simpa only [HeadCompile.Kernel.compileAt] using reference_correct (.affine a b off) env lo hi hlo
  | integer a =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.integer a) env lo hi skip rows hc
    · simpa only [HeadCompile.Kernel.compileAt] using reference_correct (.integer a) env lo hi hlo
  | add a b ha hb =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.add a b) env lo hi skip rows hc
    · exact add_correct a b env lo hi _ _ (ha false env lo hi hlo) (hb false env lo hi hlo)
  | scale c a ha =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.scale c a) env lo hi skip rows hc
    · exact scale_correct c a env lo hi _ (ha false env lo hi hlo)
  | indexScale c a ha =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.indexScale c a) env lo hi skip rows hc
    · have hs := scale_correct (c.eval env:ℚ) a env lo hi _ (ha false env lo hi hlo)
      exact correct_congr (.scale (c.eval env:ℚ) a) (.indexScale c a) env lo hi _ hs
        (fun x => by simp only [GExpr.contAt,Rat.cast_intCast])
  | choose g a b ha hb =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.choose g a b) env lo hi skip rows hc
    · apply choose_correct g a b env lo hi hlo
      intro p hp
      have hpl : 0<p.lower := hlo.trans_le ((guard_partition env lo hi g hlo).bounds p hp).1
      cases hv : p.value with
      | false => simpa only [hv,Bool.false_eq_true,ite_false] using hb false env p.lower p.upper hpl
      | true => simpa only [hv,ite_true] using ha false env p.lower p.upper hpl
  | min a b ha hb =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.min a b) env lo hi skip rows hc
    · exact extrema_correct true a b env lo hi _ _ (ha false env lo hi hlo) (hb false env lo hi hlo)
  | max a b ha hb =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.max a b) env lo hi skip rows hc
    · exact extrema_correct false a b env lo hi _ _ (ha false env lo hi hlo) (hb false env lo hi hlo)
  | sum l u body ih =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.sum l u body) env lo hi skip rows hc
    · apply sum_correct l u body env lo hi hlo
      intro p hp
      have hpl : 0<p.lower := hlo.trans_le ((bounds_partition env lo hi l u hlo).bounds p hp).1
      by_cases hs : p.value.1=p.value.2
      · simp only [if_pos hs]
        have hidx : GExpr.indices p.value.1 p.value.2=[p.value.1] := by
          rw [← hs]
          have ht : (p.value.1+1-p.value.1:ℤ)=1 := by ring
          simp [GExpr.indices,ht]
        have hbody := ih false (p.value.1::env) p.lower p.upper hpl
        refine ⟨hbody.1,?_⟩
        filter_upwards [hbody.2] with x hx r hr ha
        simpa only [hidx,GExpr.contAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
          using hx r hr ha
      · simp only [if_neg hs]
        exact fold_correct body env p.lower p.upper (GExpr.indices p.value.1 p.value.2)
          (fun i => compileAt false (i::env) p.lower p.upper body)
          (fun i _ => ih false (i::env) p.lower p.upper hpl)
  | labels order body ih =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.labels order body) env lo hi skip rows hc
    · exact fold_correct body env lo hi order (fun i => compileAt false (i::env) lo hi body)
        (fun i _ => ih false (i::env) lo hi hlo)
  | residue a =>
    rw [compileAt]
    split
    · rename_i rows hc
      exact chosen_block_correct (.residue a) env lo hi skip rows hc
    · simpa only [HeadCompile.Kernel.compileAt] using reference_correct (.residue a) env lo hi hlo

private theorem emission_correct (E : GExpr) (env : List ℤ) (lo hi : ℚ)
    (rs : List (HeadCompile.Run Form)) (h : Correct E env lo hi rs) :
    (fun x => E.contAt env x)=ᵐ[volume.restrict (Ioo (lo:ℝ) (hi:ℝ))]
      guardedAffineDensity .direct (guardedAffineEmit lo hi (rs.map HeadCompile.term)) := by
  classical
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards [HeadCompile.emittedDensity_direct_ae (rs.map HeadCompile.term) lo hi,
    h.1.covers,h.2] with x he hc hs hwin
  obtain ⟨r,hr,hact⟩ := hc hwin
  have hmap : ((rs.map HeadCompile.term).map (fun t =>
      if x∈Ioo (lo:ℝ) (hi:ℝ) ∧ rootGuard t.guards x then formValue t.form x else 0)) =
      rs.map (fun a => if a.Active x then formValue a.value x else 0) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    change (if x∈Ioo (lo:ℝ) (hi:ℝ) ∧ rootGuard (HeadCompile.term a).guards x
      then formValue (HeadCompile.term a).form x else 0)=_
    rw [HeadCompile.term_guard_iff]
    simp only [hwin,true_and]
    rfl
  have he' := he.trans (congrArg List.sum hmap)
  have hsum := HeadCompile.Run.sum_active_eq rs h.1.ordered x (fun a => formValue a.value x) r hr hact
  exact ((he'.trans hsum).trans (hs r hr hact)).symm

private theorem head_density_eq_ae (E : GExpr) (X U : ℚ) (skip : Bool) :
    guardedAffineDensity .direct (guardedAffineEmit (1/U) X (head E X U skip)) =ᵐ[volume]
      guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  by_cases hw : 0<U ∧ 1/U<X
  · have hp := one_div_pos.mpr hw.1
    have hc := emission_correct E [] (1/U) X _ (compileAt_correct E skip [] (1/U) X hp)
    have hr := HeadCompile.compileAt_emission_ae E [] (1/U) X hp
    have hc' : (fun x => E.contAt [] x)=ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
        guardedAffineDensity .direct (guardedAffineEmit (1/U) X (head E X U skip)) := by
      simpa only [head,if_pos hw] using hc
    have hr' : (fun x => E.contAt [] x)=ᵐ[volume.restrict (Ioo ((1/U:ℚ):ℝ) (X:ℝ))]
        guardedAffineDensity .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
      simpa only [GExpr.compileHead,HeadCompile.Kernel.runs_eq,HeadCompile.runs,if_pos hw] using hr
    have hlocal := hc'.symm.trans hr'
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hlocal] with x hx
    by_cases hm : x∈Ioo ((1/U:ℚ):ℝ) (X:ℝ)
    · exact hx hm
    · rw [headDensity_zero_outside (1/U) X (head E X U skip) hm,
        headDensity_zero_outside (1/U) X (E.compileHead X U) hm]
  · simp only [head,if_neg hw,GExpr.compileHead,HeadCompile.Kernel.runs,if_neg hw,List.map_nil]
    exact Filter.EventuallyEq.rfl

private theorem head_value_eq (E : GExpr) (X U : ℚ) (skip : Bool) :
    guardedAffineValue .direct (guardedAffineEmit (1/U) X (head E X U skip)) =
      guardedAffineValue .direct (guardedAffineEmit (1/U) X (E.compileHead X U)) := by
  have he := integral_congr_ae (head_density_eq_ae E X U skip)
  rw [guardedAffine_guards_eval .direct (1/U) X (head E X U skip) (by intro h; cases h),
    guardedAffine_guards_eval .direct (1/U) X (E.compileHead X U) (by intro h; cases h)] at he
  exact_mod_cast he

#print axioms head_value_eq

end GExpr.ChartCompile
end CatalanCore.Uniform.Content.Generic.UR
