module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.PartitionGeometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseOrder
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode.FiniteGaps
open Set Band
open CatalanCore.Uniform.Decay.Class
variable (bs : List (ℝ×ℝ))
noncomputable def between (i : Fin (bs.length-1)) : ℝ×ℝ :=
  ((bs.get ⟨i.val,by omega⟩).2,(bs.get ⟨i.val+1,by omega⟩).1)
 theorem block_bounds (hspan : ∀ iv∈bs,iv.1 ≤ iv.2)
    (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1))
    (i : Fin (bs.length-1)) (j : Fin bs.length) :
    (bs.get j).2 ≤ (between bs i).1 ∨ (between bs i).2 ≤ (bs.get j).1 := by
  by_cases hj : j.val ≤ i.val
  · left
    by_cases he : j.val=i.val
    · have heq : j=(⟨i.val,by omega⟩ : Fin bs.length) := Fin.ext he
      simp only [between,heq,le_refl]
    · have hh := horder.rel_get_of_lt (show j < (⟨i.val,by omega⟩ : Fin bs.length) by simp only [Fin.lt_def]; omega)
      exact hh.le.trans (hspan _ (List.get_mem bs _))
  · right
    by_cases he : j.val=i.val+1
    · have heq : j=(⟨i.val+1,by omega⟩ : Fin bs.length) := Fin.ext he
      simp only [between,heq,le_refl]
    · have hh := horder.rel_get_of_lt (show (⟨i.val+1,by omega⟩ : Fin bs.length) < j by simp only [Fin.lt_def]; omega)
      exact (hspan _ (List.get_mem bs _)).trans hh.le
 theorem between_order (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1)) (i : Fin (bs.length-1)) :
    (between bs i).1 < (between bs i).2 :=
  horder.rel_get_of_lt (show (⟨i.val,by omega⟩ : Fin bs.length) < ⟨i.val+1,by omega⟩ by simp only [Fin.lt_def]; omega)
 theorem between_ends (i : Fin (bs.length-1)) :
    (between bs i).1∈Phase.endpoints bs ∧ (between bs i).2∈Phase.endpoints bs := by
  constructor
  · exact Phase.mem_endpoints.mpr ⟨bs.get ⟨i.val,by omega⟩,List.get_mem bs _,Or.inr rfl⟩
  · exact Phase.mem_endpoints.mpr ⟨bs.get ⟨i.val+1,by omega⟩,List.get_mem bs _,Or.inl rfl⟩
 theorem between_no_cuts (hspan : ∀ iv∈bs,iv.1 ≤ iv.2)
    (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1)) (i : Fin (bs.length-1)) :
    ∀ q∈Phase.endpoints bs,q ≤ (between bs i).1 ∨ (between bs i).2 ≤ q := by
  intro q hq
  obtain ⟨iv,hiv,hq⟩ := Phase.mem_endpoints.mp hq
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hiv
  rcases block_bounds bs hspan horder i j with hh|hh
  · left
    rcases hq with rfl|rfl
    · exact (hspan _ (List.get_mem bs j)).trans hh
    · exact hh
  · right
    rcases hq with rfl|rfl
    · exact hh
    · exact hh.trans (hspan _ (List.get_mem bs j))
 theorem gap_mem_iff {D : ClassDRationalDesign} (N : Numbers D) (iv : ℝ×ℝ) :
    iv∈N.gapPairs ↔ (iv.1∈densityCuts N.data N.J ∧ iv.2∈densityCuts N.data N.J) ∧
      iv.1 < iv.2 ∧ (∀q∈densityCuts N.data N.J,q ≤ iv.1 ∨ iv.2 ≤ q) ∧
      (∀bv∈N.intervals,iv.2 ≤ bv.1 ∨ bv.2 ≤ iv.1) := by
  classical
  rcases iv with ⟨a,b⟩
  simp [Numbers.gapPairs]
 theorem between_gap {D : ClassDRationalDesign} (N : Numbers D)
    (hspan : ∀iv∈bs,iv.1 ≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1))
    (hcuts : Phase.endpoints bs=densityCuts N.data N.J)
    (hbands : ∀iv∈N.intervals,iv∈bs) (i : Fin (bs.length-1)) : between bs i∈N.gapPairs := by
  apply (gap_mem_iff N _).mpr
  refine ⟨?_,between_order bs horder i,?_,?_⟩
  · simpa only [hcuts] using between_ends bs i
  · simpa only [hcuts] using between_no_cuts bs hspan horder i
  · intro bv hb
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (hbands bv hb)
    exact (block_bounds bs hspan horder i j).symm
 theorem gap_exhaustion {D : ClassDRationalDesign} (N : Numbers D)
    (hspan : ∀iv∈bs,iv.1 ≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1))
    (hcuts : Phase.endpoints bs=densityCuts N.data N.J)
    (hkinds : ∀iv∈bs,iv.1=iv.2 ∨ iv∈N.intervals)
    {iv : ℝ×ℝ} (hi : iv∈N.gapPairs) : ∃ i : Fin (bs.length-1),iv=between bs i := by
  have hp := (gap_mem_iff N iv).mp hi
  let q := (iv.1+iv.2)/2
  have hq : q∈Ioo iv.1 iv.2 := by constructor <;> dsimp only [q] <;> linarith [hp.2.1]
  have hn : q∉densityCuts N.data N.J := by
    intro hc
    rcases hp.2.2.1 q hc with hh|hh <;> linarith [hq.1,hq.2]
  have hdich : ∀bv∈bs,q < bv.1 ∨ bv.2 ≤ q := by
    intro bv hb
    by_cases hh : q < bv.1
    · exact Or.inl hh
    · right
      rcases hkinds bv hb with he|hband
      · rw [←he]; exact le_of_not_gt hh
      · rcases hp.2.2.2 bv hband with hh'|hh' <;> linarith [hq.1,hq.2]
  obtain ⟨k,hk,hbefore,hafter⟩ := Phase.ordered_split bs hspan horder q hdich
  have hk0 : 0 < k := by
    by_contra hh
    have he : k=0 := by omega
    obtain ⟨bv,hbv,hv⟩ := Phase.mem_endpoints.mp (hcuts.symm ▸ hp.1.1)
    have ht := hafter bv (by simpa [he] using hbv)
    rcases hv with hv|hv <;> linarith [hq.1,hspan bv hbv]
  have hkl : k < bs.length := by
    by_contra hh
    have he : k=bs.length := by omega
    obtain ⟨bv,hbv,hv⟩ := Phase.mem_endpoints.mp (hcuts.symm ▸ hp.1.2)
    have ht := hbefore bv (by simpa [he] using hbv)
    rcases hv with hv|hv <;> linarith [hq.2,hspan bv hbv]
  let i : Fin (bs.length-1) := ⟨k-1,by omega⟩
  have hkpred : k-1+1=k := by omega
  have hlow : (between bs i).1 ≤ q := by
    apply hbefore
    apply List.mem_take_iff_getElem.mpr
    exact ⟨k-1,by omega,rfl⟩
  have hhigh : q < (between bs i).2 := by
    change q < (bs.get ⟨k-1+1,by omega⟩).1
    apply hafter
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨0,by omega,?_⟩
    simp only [Nat.add_zero,List.get_eq_getElem,hkpred]
  have hlo : (between bs i).1 < q := lt_of_le_of_ne hlow (by
    intro he
    exact hn (he ▸ (hcuts ▸ (between_ends bs i).1)))
  refine ⟨i,?_⟩
  exact NumbersAux.adjacent_pair_unique (densityCuts N.data N.J) hp.1
    (by simpa only [hcuts] using between_ends bs i) hq ⟨hlo,hhigh⟩ hp.2.2.1
    (by simpa only [hcuts] using between_no_cuts bs hspan horder i)
 theorem between_injective (hspan : ∀ iv∈bs,iv.1 ≤ iv.2)
    (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1)) : Function.Injective (between bs) := by
  have strict {i j : Fin (bs.length-1)} (h : i < j) : (between bs i).1 < (between bs j).1 := by
    have ho := horder.rel_get_of_lt (show (⟨i.val,by omega⟩ : Fin bs.length) < ⟨j.val,by omega⟩ from h)
    exact ho.trans_le (hspan _ (List.get_mem bs _))
  intro i j he
  have hv := congrArg Prod.fst he
  rcases lt_trichotomy i j with h|h|h
  · exact ((not_lt_of_ge hv.ge) (strict h)).elim
  · exact h
  · exact ((not_lt_of_ge hv.le) (strict h)).elim
 theorem gap_permutation {D : ClassDRationalDesign} (N : Numbers D)
    (hspan : ∀ iv∈bs,iv.1 ≤ iv.2) (horder : bs.Pairwise (fun iv jv => iv.2 < jv.1))
    (hcuts : Phase.endpoints bs=densityCuts N.data N.J)
    (hkinds : ∀ iv∈bs,iv.1=iv.2 ∨ iv∈N.intervals)
    (hbands : ∀ iv∈N.intervals,iv∈bs) : N.gapPairs.Perm (List.ofFn (between bs)) := by
  apply (List.perm_ext_iff_of_nodup N.gapPairs_nodup
    (List.nodup_ofFn_ofInjective (between_injective bs hspan horder))).mpr
  intro iv
  constructor
  · intro hi
    obtain ⟨i,rfl⟩ := gap_exhaustion bs N hspan horder hcuts hkinds hi
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro hi
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    exact between_gap bs N hspan horder hcuts hbands i
#print axioms gap_exhaustion
#print axioms gap_permutation
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.EndpointCode.FiniteGaps
