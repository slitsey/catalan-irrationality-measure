module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseTableGeometry
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

/-- Compile one finite, decidable box receipt into every gap and band phase
derivation. Cut coverage, topology, Taylor witnesses and sign proofs are internal. -/
noncomputable def Table.certificate_of_check {v : ℕ} (T : Table v) (f : AlgebraicFamily v)
    (n : NumbersAlgebra D) (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x)
    (hm : Matches f n x) (hc : T.check f lo hi=true) : NumbersAlgebra.PhaseChain.Certificate n := by
  apply certificate_of_ordered_check n (T.orderedFacts f n lo hi hx hm hc)
  rw [Table.realPlan,Plan.reindex_check]
  exact (T.receipts f lo hi hc).plan

theorem Table.phase_fields_of_check {v : ℕ} (T : Table v) (f : AlgebraicFamily v)
    (n : NumbersAlgebra D) (lo hi : Fin v→ℚ) {x : Fin v→ℝ} (hx : InBox lo hi x)
    (hm : Matches f n x) (hc : T.check f lo hi=true)
    (hphase : n.phaseValue=(Real.pi : ℂ)*Complex.I) : NumbersAlgebra.PhaseChain.Fields n :=
  n.phase_fields hphase (T.certificate_of_check f n lo hi hx hm hc)

#print axioms Table.certificate_of_check
#print axioms Table.phase_fields_of_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

