module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Cover.Finite

@[expose] public section

set_option autoImplicit false

open Filter Topology Set Bornology Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.CoverProof

/-- Marked points determine the only chart centers whose larger charts may contain them. -/
theorem finite_charts_proof {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (hpoint : ∀ z : ℂ, ∃ U : Set ℂ, z ∈ U ∧ Nonempty (Local P C δ D U))
    (hinfty : ∃ U : Set ℂ, U ∈ cobounded ℂ ∧ Nonempty (Local P C δ D U)) :
    Nonempty (Charts P C δ D) := by
  classical
  have hmarks : (marked C).Finite := by simp [marked]
  choose U hUmem hLoc using hpoint
  let L : ∀ z, Local P C δ D (U z) := fun z => Classical.choice (hLoc z)
  let W : ℂ → Set ℂ := fun z => (U z ∩ ball z 1) \ (marked C \ {z})
  have hWo : ∀ z, IsOpen (W z) := fun z =>
    ((L z).open_set.inter isOpen_ball).sdiff (hmarks.sdiff).isClosed
  have hWself : ∀ z, z ∈ W z := by
    intro z
    exact ⟨⟨hUmem z, mem_ball_self zero_lt_one⟩, fun hz => hz.2 rfl⟩
  have hWU : ∀ z, W z ⊆ U z := fun z w hw => hw.1.1
  let LW : ∀ z, Local P C δ D (W z) := fun z => (L z).restrict (hWo z) (hWU z)
  have hWb : ∀ z, IsBounded (W z) := fun z => isBounded_ball.subset (fun w hw => hw.1.2)
  have hWmark : ∀ q ∈ marked C, ∀ z, q ∈ W z → q = z := by
    intro q hq z hqW
    by_contra hqz
    exact hqW.2 ⟨hq, hqz⟩
  obtain ⟨Uinf, hUinf, hLinf⟩ := hinfty
  let Linf : Local P C δ D Uinf := Classical.choice hLinf
  let E := Uinf \ marked C
  have hEo : IsOpen E := Linf.open_set.sdiff hmarks.isClosed
  have hEU : E ⊆ Uinf := sdiff_subset
  let LE : Local P C δ D E := Linf.restrict hEo hEU
  have hEt : E ∈ cobounded ℂ := inter_mem hUinf hmarks.isBounded
  have hEc : IsCompact Eᶜ := Metric.isCompact_of_isClosed_isBounded hEo.isClosed_compl
    (Bornology.isBounded_compl_iff.mpr hEt)
  obtain ⟨s, hs⟩ := hEc.elim_finite_subcover W hWo
    (fun z _ => mem_iUnion.mpr ⟨z, hWself z⟩)
  let ι := Option {z : ℂ // z ∈ s}
  let A : ι → Set ℂ := fun i => match i with
    | none => E
    | some z => W z.val
  let LA : ∀ i : ι, Local P C δ D (A i) := fun i => match i with
    | none => LE
    | some z => LW z.val
  have hAc : ∀ z, ∃ i : ι, z ∈ A i := by
    intro z
    by_cases hz : z ∈ E
    · exact ⟨none, hz⟩
    · obtain ⟨w, hws, hzw⟩ := mem_iUnion₂.mp (hs hz)
      exact ⟨some ⟨w, hws⟩, hzw⟩
  have hAb : ∀ i : ι, i ≠ none → IsBounded (A i) := by
    intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some z => exact hWb z.val
  have hAu : ∀ q ∈ marked C, ∀ i j : ι, q ∈ A i → q ∈ A j → i = j := by
    intro q hq i j hqi hqj
    cases i with
    | none => exact (hqi.2 hq).elim
    | some p =>
      cases j with
      | none => exact (hqj.2 hq).elim
      | some r =>
        have hp : q = p.val := hWmark q hq p.val hqi
        have hr : q = r.val := hWmark q hq r.val hqj
        exact congrArg some (Subtype.ext (hp.symm.trans hr))
  exact charts_of_finite (none : ι) A LA hAc hAb hAu

#print axioms finite_charts_proof

end CatalanCore.Uniform.Decay.Machine.RH.Solves.CoverProof

