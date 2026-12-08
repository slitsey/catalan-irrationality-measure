module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period

/-- A continuous family with one zero in a compact fibre has a continuous zero section. -/
theorem continuous_zero_section {T K : Type*} [TopologicalSpace T] [TopologicalSpace K] [CompactSpace K]
    {n : ℕ} (F : T×K → (Fin n → ℝ)) (hF : Continuous F)
    (h : ∀t,∃!y : K,F (t,y)=0) :
    ∃g : T → K,Continuous g ∧ (∀t,F (t,g t)=0) ∧ ∀t y,F (t,y)=0 → y=g t := by
  classical
  let g : T → K := fun t => (h t).choose
  have hg : ∀t,F (t,g t)=0 := fun t => (h t).choose_spec.1
  have hu : ∀t y,F (t,y)=0 → y=g t := fun t y hy => (h t).choose_spec.2 y hy
  refine ⟨g,?_,hg,hu⟩
  apply continuous_of_isClosed_graph
  have hc : IsClosed {p : T×K | F p=0} := isClosed_eq hF continuous_const
  convert hc using 1
  ext p
  rcases p with ⟨t,y⟩
  change (g t=y) ↔ F (t,y)=0
  constructor
  · intro he
    rw [← he]
    exact hg t
  · intro hp
    exact (hu t y hp).symm

#print axioms continuous_zero_section
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period
