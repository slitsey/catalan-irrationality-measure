module

public import CatalanCore.Uniform.Root.G239.Curve.BranchNodes
public import CatalanCore.Uniform.Root.G239.Curve.RootExhaustion

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial AlgebraicData

noncomputable def branchLabels (t : NodeParameter) : Fin 6 ⊕ Fin 3 → ℂ :=
  Sum.elim (fun i => (branchRoot t i : ℂ)) (nodeTriple (familyData t).ca (familyData t).w)
def branchWeights : Fin 6 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)

theorem branchLabels_injective (t : NodeParameter) : Function.Injective (branchLabels t) := by
  intro i j he
  cases i with
  | inl a =>
    cases j with
    | inl b => exact congrArg Sum.inl ((branchRoot_strictMono t).injective (Complex.ofReal_injective he))
    | inr b => exact False.elim (branchRoot_ne_nodeTriple t a b he)
  | inr a =>
    cases j with
    | inl b => exact False.elim (branchRoot_ne_nodeTriple t b a he.symm)
    | inr b =>
      apply congrArg Sum.inr
      apply nodeTriple_injective (familyData t).ca (familyData t).w (by linarith [familyData_im t])
      exact he

theorem branchLabels_multiplicity (t : NodeParameter) (i : Fin 6 ⊕ Fin 3) :
    branchWeights i≤(familyData t).branchPolynomial.rootMultiplicity (branchLabels t i) := by
  have hq := family_branchPolynomial_ne_zero t
  cases i with
  | inl j =>
    apply (Polynomial.le_rootMultiplicity_iff hq).mpr
    simpa only [branchWeights,branchLabels,Sum.elim_inl,pow_one] using
      (Polynomial.dvd_iff_isRoot.mpr (branchRoot_zero t j))
  | inr j =>
    exact (Polynomial.le_rootMultiplicity_iff hq).mpr (nodeTriple_double t j)

theorem family_branch_roots_exhaust (t : NodeParameter) :
    (familyData t).branchPolynomial.roots=weightedRoots (branchLabels t) branchWeights := by
  apply roots_eq_weighted_of_degree _ _ _ (branchLabels_injective t) (branchLabels_multiplicity t)
  have hd := (familyData t).branchPolynomial_degree (by decide : 0<CatalanCore.GNV.g239.n0)
  have hm : (∑ i : Fin 6 ⊕ Fin 3, branchWeights i)=12 := by
    norm_num [branchWeights,Fintype.sum_sum_type]
  simpa only [hm] using hd

theorem branchLabels_exact_multiplicity (t : NodeParameter) (i : Fin 6 ⊕ Fin 3) :
    (familyData t).branchPolynomial.rootMultiplicity (branchLabels t i) = branchWeights i := by
  classical
  rw [← Polynomial.count_roots,family_branch_roots_exhaust]
  exact weightedRoots_count _ _ (branchLabels_injective t) i

theorem branchRoot_multiplicity (t : NodeParameter) (i : Fin 6) :
    (familyData t).branchPolynomial.rootMultiplicity (branchRoot t i : ℂ) = 1 :=
  branchLabels_exact_multiplicity t (Sum.inl i)

theorem family_branch_zero_iff (t : NodeParameter) (z : ℂ) :
    (familyData t).branchPolynomial.eval z = 0 ↔ ∃ i, branchLabels t i = z := by
  classical
  change (familyData t).branchPolynomial.IsRoot z ↔ _
  rw [← Polynomial.mem_roots (family_branchPolynomial_ne_zero t),family_branch_roots_exhaust,
    mem_weightedRoots]
  constructor
  · rintro ⟨i,_,hi⟩; exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨i,?_,hi⟩
    cases i <;> norm_num [branchWeights]

#print axioms family_branch_roots_exhaust

end CatalanCore.Uniform.Root.G239.Curve
