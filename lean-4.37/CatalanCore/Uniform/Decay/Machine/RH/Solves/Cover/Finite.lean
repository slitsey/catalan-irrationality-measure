module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Cover.Restrict

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.CoverProof

/-- In a finite cover, boundedness of the other sets forces the distinguished set to
contain a neighborhood of infinity. -/
theorem top_cobounded {ι : Type*} [Finite ι] (top : ι) (U : ι → Set ℂ)
    (hc : ∀ z, ∃ i, z ∈ U i) (hb : ∀ i, i ≠ top → IsBounded (U i)) :
    U top ∈ cobounded ℂ := by
  apply Bornology.isBounded_compl_iff.mp
  have hrest : IsBounded (⋃ i : {i : ι // i ≠ top}, U i.val) :=
    isBounded_iUnion.mpr (fun i => hb i.val i.property)
  apply hrest.subset
  intro z hz
  obtain ⟨i, hi⟩ := hc z
  have hitop : i ≠ top := fun h => hz (h ▸ hi)
  exact mem_iUnion.mpr ⟨⟨i, hitop⟩, hi⟩

/-- Two applications of the finite shrinking lemma supply the nested covers required by Charts. -/
theorem charts_of_finite {ι : Type} [Fintype ι] {P : Parameters} {C : Curve P}
    {δ : ℝ} {D : Lenses} (top : ι) (A : ι → Set ℂ)
    (L : ∀ i, Local P C δ D (A i)) (hc : ∀ z, ∃ i, z ∈ A i)
    (hb : ∀ i, i ≠ top → IsBounded (A i))
    (hunique : ∀ z ∈ marked C, ∀ i j, z ∈ A i → z ∈ A j → i = j) :
    Nonempty (Charts P C δ D) := by
  classical
  have hAc : ⋃ i, A i = univ := eq_univ_iff_forall.mpr (fun z => mem_iUnion.mpr (hc z))
  obtain ⟨U, hUc, hUo, hUA⟩ := exists_iUnion_eq_closure_subset (fun i => (L i).open_set)
    (fun _ => Set.toFinite _) hAc
  obtain ⟨W, hWc, hWo, hWU⟩ := exists_iUnion_eq_closure_subset hUo
    (fun _ => Set.toFinite _) hUc
  have hUc' : ∀ z, ∃ i, z ∈ U i := fun z => mem_iUnion.mp (hUc ▸ mem_univ z)
  have hWc' : ∀ z, ∃ i, z ∈ W i := fun z => mem_iUnion.mp (hWc ▸ mem_univ z)
  have hUb : ∀ i, i ≠ top → IsBounded (U i) :=
    fun i hi => (hb i hi).subset (subset_closure.trans (hUA i))
  have hVb : ∀ i, i ≠ top → IsBounded (closure (W i)) :=
    fun i hi => (hUb i hi).subset (hWU i)
  have hVcover : ∀ z, ∃ i, z ∈ interior (closure (W i)) := by
    intro z
    obtain ⟨i, hi⟩ := hWc' z
    exact ⟨i, (hWo i).subset_interior_iff.mpr subset_closure hi⟩
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hne (i : Fin (Fintype.card ι)) (hi : i ≠ e top) : e.symm i ≠ top := by
    intro he
    exact hi (by simpa using congrArg e he)
  let c : Cover (Fin (Fintype.card ι)) := {
    U := fun i => U (e.symm i)
    isOpen := fun i => hUo (e.symm i)
    covers := fun z => by
      obtain ⟨i, hi⟩ := hUc' z
      exact ⟨e i, by simpa using hi⟩
    top := e top
    top_mem := by simpa using top_cobounded top U hUc' hUb }
  refine ⟨{
    count := Fintype.card ι
    cover := c
    large := fun i => A (e.symm i)
    chart := fun i => L (e.symm i)
    subordinate := fun i => hUA (e.symm i)
    bounded := fun i hi => hUb (e.symm i) (hne i hi)
    marked_unique := ?_
    V := fun i => closure (W (e.symm i))
    closed_V := fun _ => isClosed_closure
    V_subset := fun i => hWU (e.symm i)
    V_cover := ?_
    V_bounded := fun i hi => hVb (e.symm i) (hne i hi)
    V_top := ?_ }⟩
  · intro z hz i j hi hj
    exact e.symm.injective (hunique z hz (e.symm i) (e.symm j) hi hj)
  · intro z
    obtain ⟨i, hi⟩ := hVcover z
    exact ⟨e i, by simpa using hi⟩
  · have hcV : ∀ z, ∃ i, z ∈ closure (W i) := by
      intro z
      obtain ⟨i, hi⟩ := hVcover z
      exact ⟨i, interior_subset hi⟩
    simpa [c] using top_cobounded top (fun i => closure (W i)) hcV hVb

#print axioms charts_of_finite

end CatalanCore.Uniform.Decay.Machine.RH.Solves.CoverProof
