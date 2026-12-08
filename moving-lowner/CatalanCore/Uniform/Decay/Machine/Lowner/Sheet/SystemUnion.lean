module

public import CatalanCore.Uniform.Decay.Machine.CauchyRep

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex

/-- Assemble disjoint analytic components without changing their jump densities. -/
def unionSystem {ι κ : Type} [Fintype ι] [Fintype κ] (S : LegSystem ι) (R : LegSystem κ)
    (hSR : ∀ i, Disjoint (S.L i).arc R.supp) (hRS : ∀ j, Disjoint (R.L j).arc S.supp) :
    LegSystem (ι ⊕ κ) where
  L := Sum.elim S.L R.L
  h := Sum.elim S.h R.h
  hh := by intro i; cases i with | inl i => exact S.hh i | inr j => exact R.hh j
  Sg := S.Sg ∪ R.Sg
  Sg_finite := S.Sg_finite.union R.Sg_finite
  ends := by
    intro i
    cases i with
    | inl i => exact ⟨Or.inl (S.ends i).1,Or.inl (S.ends i).2⟩
    | inr j => exact ⟨Or.inr (R.ends j).1,Or.inr (R.ends j).2⟩
  arc_Sg := by
    intro i
    cases i with
    | inl i => exact disjoint_union_right.mpr ⟨S.arc_Sg i,(hSR i).mono_right R.Sg_subset⟩
    | inr j => exact disjoint_union_right.mpr ⟨(hRS j).mono_right S.Sg_subset,R.arc_Sg j⟩
  arc_disj := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact S.arc_disj i j (by intro he; subst j; exact hij rfl)
      | inr j => exact (hSR i).mono_right (fun z hz => Or.inl (mem_iUnion.mpr ⟨j,hz⟩))
    | inr i =>
      cases j with
      | inl j => exact (hRS i).mono_right (fun z hz => Or.inl (mem_iUnion.mpr ⟨j,hz⟩))
      | inr j => exact R.arc_disj i j (by intro he; subst j; exact hij rfl)

theorem analyticLeg_arc_ends (L : AnalyticLeg) : Disjoint L.arc {L.γ 0,L.γ 1} := by
  apply Set.disjoint_left.mpr
  rintro z ⟨t,ht,rfl⟩ hz
  rcases mem_insert_iff.mp hz with he | he
  · have hh := L.injOn (Ioo_subset_Icc_self ht) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (by simpa using he)
    exact ht.1.ne' hh
  · have hh := L.injOn (Ioo_subset_Icc_self ht) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by simpa using mem_singleton_iff.mp he)
    exact ht.2.ne hh

def singleSystem (L : AnalyticLeg) (h : ℂ → ℂ) (hh : DifferentiableOn ℂ h L.W) : LegSystem Unit where
  L := fun _ => L
  h := fun _ => h
  hh := fun _ => hh
  Sg := {L.γ 0,L.γ 1}
  Sg_finite := (Set.finite_singleton _).insert _
  ends := by intro _; simp
  arc_Sg := fun _ => analyticLeg_arc_ends L
  arc_disj := by intro i j hij; exact False.elim (hij (Subsingleton.elim i j))

@[simp] theorem unionSystem_transform {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : LegSystem ι) (R : LegSystem κ) (hSR hRS) (z : ℂ) :
    (unionSystem S R hSR hRS).T z = S.T z + R.T z := by
  simp [LegSystem.T,unionSystem,Fintype.sum_sum_type]

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.unionSystem_transform
