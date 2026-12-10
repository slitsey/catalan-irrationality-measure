module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBranchRoots
public import CatalanCore.Uniform.Root.G239.Curve.BranchEvaluation
public import CatalanCore.Uniform.Root.G239.Curve.NodeCore

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open AlgebraicData

noncomputable def branchRoot (t : NodeParameter) : Fin 6 → ℝ :=
  Classical.choose (family_branch_roots t)

theorem branchRoot_bracket (t : NodeParameter) (i : Fin 6) :
    branchRoot t i∈Set.Ioo (familyBranchLower i) (familyBranchUpper i) :=
  (Classical.choose_spec (family_branch_roots t) i).1

theorem branchRoot_delta_zero (t : NodeParameter) (i : Fin 6) :
    (familyData t).deltaPolynomial.eval (branchRoot t i : ℂ)=0 :=
  (Classical.choose_spec (family_branch_roots t) i).2

theorem branchRoot_nopole (t : NodeParameter) (i : Fin 6) : branchRoot t i≠0 ∧ branchRoot t i≠1 := by
  have hh := branchRoot_bracket t i
  constructor
  all_goals
    intro he
    rw [he] at hh
    fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh

theorem branchRoot_zero (t : NodeParameter) (i : Fin 6) :
    (familyData t).branchPolynomial.eval (branchRoot t i : ℂ)=0 := by
  apply ((familyData t).branchPolynomial_zero_iff _ _ _).mpr (branchRoot_delta_zero t i)
  · exact_mod_cast (branchRoot_nopole t i).1
  · exact_mod_cast (branchRoot_nopole t i).2

theorem branchRoot_strictMono (t : NodeParameter) : StrictMono (branchRoot t) := by
  intro i j hij
  have hi := branchRoot_bracket t i
  have hj := branchRoot_bracket t j
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [familyBranchLower,familyBranchUpper] at hi hj ⊢ <;> linarith

theorem branchRoot_ne_ca (t : NodeParameter) (i : Fin 6) : branchRoot t i≠(familyData t).ca := by
  have hh := branchRoot_bracket t i
  obtain ⟨hlo,hhi⟩ := familyData_ca_bounds t
  intro he
  rw [he] at hh
  fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh <;> linarith

theorem family_branchPolynomial_ne_zero (t : NodeParameter) : (familyData t).branchPolynomial≠0 :=
  (familyData t).branchPolynomial_ne_zero_of_branch_value _ (ne_of_gt (familyGeometrySign000 t))

#print axioms branchRoot_zero
#print axioms branchRoot_strictMono

end CatalanCore.Uniform.Root.G239.Curve
