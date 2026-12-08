module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Gaps
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux
open Set

/-- A finite ordered cut set supplies a unique consecutive pair around a
non-cut point bracketed by two of its members. -/
theorem exists_adjacent_pair (cuts : Finset ℝ) {x l r : ℝ}
    (hl : l∈cuts) (hr : r∈cuts) (hlx : l< x) (hxr : x< r) (hx : x∉cuts) :
    ∃ a∈cuts, ∃ b∈cuts, a< x ∧ x< b ∧ ∀ q∈cuts, q≤ a ∨ b≤ q := by
  classical
  let low := cuts.filter (fun q => q< x)
  let high := cuts.filter (fun q => x< q)
  have hlo : low.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,hlx⟩⟩
  have hhi : high.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,hxr⟩⟩
  let a := low.max' hlo
  let b := high.min' hhi
  have ha := Finset.mem_filter.mp (low.max'_mem hlo)
  have hb := Finset.mem_filter.mp (high.min'_mem hhi)
  refine ⟨a,ha.1,b,hb.1,ha.2,hb.2,?_⟩
  intro q hq
  have hqx : q≠x := by intro hh; exact hx (hh ▸ hq)
  rcases lt_or_gt_of_ne hqx with hlt | hgt
  · exact Or.inl (low.le_max' q (Finset.mem_filter.mpr ⟨hq,hlt⟩))
  · exact Or.inr (high.min'_le q (Finset.mem_filter.mpr ⟨hq,hgt⟩))

 theorem adjacent_pair_unique (cuts : Finset ℝ) {x : ℝ} {iv jv : ℝ × ℝ}
    (hi : iv.1∈cuts ∧ iv.2∈cuts) (hj : jv.1∈cuts ∧ jv.2∈cuts)
    (hix : x∈Ioo iv.1 iv.2) (hjx : x∈Ioo jv.1 jv.2)
    (hic : ∀ q∈cuts, q≤ iv.1 ∨ iv.2≤ q) (hjc : ∀ q∈cuts, q≤ jv.1 ∨ jv.2≤ q) : iv= jv := by
  apply Prod.ext
  · apply le_antisymm
    · rcases hjc iv.1 hi.1 with h | h
      · exact h
      · linarith [hix.1,hjx.2]
    · rcases hic jv.1 hj.1 with h | h
      · exact h
      · linarith [hjx.1,hix.2]
  · apply le_antisymm
    · rcases hic jv.2 hj.2 with h | h
      · linarith [hjx.2,hix.1]
      · exact h
    · rcases hjc iv.2 hi.2 with h | h
      · linarith [hix.2,hjx.1]
      · exact h

 theorem sum_unique {α : Type*} [DecidableEq α] (xs : List α) (f : α→ℝ) (a : α)
    (hn : xs.Nodup) (ha : a∈xs) (hz : ∀ b∈xs, b≠a → f b=0) : (xs.map f).sum= f a := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    obtain ⟨hbn,hbs⟩ := List.nodup_cons.mp hn
    by_cases he : b= a
    · subst b
      have ht : (bs.map f).sum=0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
        exact hz c (List.mem_cons_of_mem _ hc) (by intro hh; exact hbn (hh ▸ hc))
      simp only [List.map_cons,List.sum_cons,ht,add_zero]
    · have ha' : a∈bs := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [List.map_cons,List.sum_cons,hz b (by simp) he,zero_add]
      exact ih hbs ha' (fun c hc hca => hz c (List.mem_cons_of_mem _ hc) hca)
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAux

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

 theorem intervals_nodup : n.intervals.Nodup := by
  have hne : n.old≠n.probe := by
    intro hh
    have he := congrArg Prod.snd hh
    linarith [n.old_negative,n.probe_order.1,n.probe_order.2.1]
  rw [n.interval_layout]
  cases hb : n.oldBand <;> cases hp : n.openedProbe <;> simp [hb,hp,hne]

 theorem gapPairs_nodup : n.gapPairs.Nodup := by
  classical
  exact ((densityCuts n.data n.J).nodup_toList.product (densityCuts n.data n.J).nodup_toList).filter _

 theorem gap_pair_ends {iv : ℝ × ℝ} (hi : iv∈n.gapPairs) :
    iv.1∈densityCuts n.data n.J ∧ iv.2∈densityCuts n.data n.J := by
  classical
  have hh := List.mem_product.mp (List.mem_filter.mp hi).1
  exact ⟨Finset.mem_toList.mp hh.1,Finset.mem_toList.mp hh.2⟩

 theorem band_pair_ends {iv : ℝ × ℝ} (hi : iv∈n.intervals) :
    iv.1∈densityCuts n.data n.J ∧ iv.2∈densityCuts n.data n.J := by
  have hh := n.toNumbersAlgebra.certificate.endpoint_roots hi
  constructor <;> simp [densityCuts,hh.1,hh.2]

 theorem no_cut_in_band {iv : ℝ × ℝ} (hi : iv∈n.intervals) {x : ℝ} (hx : x∈Ioo iv.1 iv.2) :
    x∉densityCuts n.data n.J := by
  classical
  have hu := n.toNumbersAlgebra.certificate.closed_uncharged n.admissible n.endpoints_uncharged hi ⟨hx.1.le,hx.2.le⟩
  intro hc
  simp only [densityCuts,Finset.mem_union,Multiset.mem_toFinset,List.mem_toFinset,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with (hP | hroot) | h0 | h1 | he | hJ
  · have hz := (Polynomial.mem_roots (P_polynomial_ne_zero n.data n.admissible)).mp hP
    apply hu.1
    rw [eval_real]
    exact_mod_cast hz
  · exact negative_discriminant_avoids_roots n.data n.admissible
      (n.toNumbersAlgebra.certificate.negative_inside n.admissible hi hx) x hroot rfl
  · exact baseUncharged_ne_zero n.data hu h0
  · exact hu.2.1 h1
  · exact hu.2.2 he
  · rcases n.toNumbersAlgebra.J_outside iv hi with hh | hh <;> linarith [hx.1,hx.2]

 theorem band_no_interior_cuts {iv : ℝ × ℝ} (hi : iv∈n.intervals) :
    ∀ q∈densityCuts n.data n.J, q≤ iv.1 ∨ iv.2≤ q := by
  intro q hq
  by_cases hl : q≤ iv.1
  · exact Or.inl hl
  · right
    by_contra hr
    exact n.no_cut_in_band hi ⟨lt_of_not_ge hl,lt_of_not_ge hr⟩ hq

 theorem interval_hit_unique {iv jv : ℝ × ℝ} (hi : iv∈n.intervals) (hj : jv∈n.intervals)
    {x : ℝ} (hix : x∈Ioo iv.1 iv.2) (hjx : x∈Ioo jv.1 jv.2) : iv= jv :=
  NumbersAux.adjacent_pair_unique (densityCuts n.data n.J) (n.band_pair_ends hi) (n.band_pair_ends hj)
    hix hjx (n.band_no_interior_cuts hi) (n.band_no_interior_cuts hj)

 theorem gap_hit_unique {iv jv : ℝ × ℝ} (hi : iv∈n.gapPairs) (hj : jv∈n.gapPairs)
    {x : ℝ} (hix : x∈Ioo iv.1 iv.2) (hjx : x∈Ioo jv.1 jv.2) : iv= jv :=
  NumbersAux.adjacent_pair_unique (densityCuts n.data n.J) (n.gap_pair_ends hi) (n.gap_pair_ends hj)
    hix hjx (n.gap_pair_properties hi).2.1 (n.gap_pair_properties hj).2.1

 theorem gap_band_disjoint {iv jv : ℝ × ℝ} (hi : iv∈n.gapPairs) (hj : jv∈n.intervals)
    {x : ℝ} (hix : x∈Ioo iv.1 iv.2) (hjx : x∈Ioo jv.1 jv.2) : False := by
  rcases (n.gap_pair_properties hi).2.2 jv hj with h | h <;> linarith [hix.1,hix.2,hjx.1,hjx.2]

 theorem exists_gap_hit {x l r : ℝ} (hl : l∈densityCuts n.data n.J) (hr : r∈densityCuts n.data n.J)
    (hlx : l< x) (hxr : x< r) (hx : x∉densityCuts n.data n.J)
    (hout : ∀ iv∈n.intervals, x∉Ioo iv.1 iv.2) : ∃ iv∈n.gapPairs, x∈Ioo iv.1 iv.2 := by
  classical
  obtain ⟨a,ha,b,hb,hax,hxb,hcuts⟩ := NumbersAux.exists_adjacent_pair _ hl hr hlx hxr hx
  refine ⟨(a,b),?_,hax,hxb⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_product.mpr ⟨Finset.mem_toList.mpr ha,Finset.mem_toList.mpr hb⟩,?_⟩
  apply decide_eq_true_eq.mpr
  refine ⟨hax.trans hxb,hcuts,?_⟩
  intro iv hiv
  have he := n.band_pair_ends hiv
  by_cases hleft : b≤ iv.1
  · exact Or.inl hleft
  · right
    by_contra hright
    have hla : iv.1≤ a := (hcuts iv.1 he.1).resolve_right hleft
    have hrb : b≤ iv.2 := (hcuts iv.2 he.2).resolve_left hright
    exact hout iv hiv ⟨hla.trans_lt hax,hxb.trans_le hrb⟩

#print axioms exists_gap_hit
#print axioms interval_hit_unique
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
