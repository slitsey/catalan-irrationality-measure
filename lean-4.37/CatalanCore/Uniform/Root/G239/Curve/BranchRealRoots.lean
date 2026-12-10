module
public import CatalanCore.Uniform.Root.G239.Curve.BranchExhaustion
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open AlgebraicData Polynomial

theorem family_branch_real_zero (t : NodeParameter) (x : ℝ)
    (hx : (familyData t).branchPolynomial.eval (x : ℂ) = 0) :
    (∃ i : Fin 6, x = branchRoot t i) ∨ x = (familyData t).ca := by
  obtain ⟨i,hi⟩ := (family_branch_zero_iff t x).mp hx
  cases i with
  | inl j => exact Or.inl ⟨j,Complex.ofReal_injective hi.symm⟩
  | inr j =>
    fin_cases j
    · right
      exact Complex.ofReal_injective hi.symm
    · have hh := congrArg Complex.im hi
      change (familyData t).w.im = (x : ℂ).im at hh
      simp only [Complex.ofReal_im] at hh
      linarith [familyData_im t]
    · have hh := congrArg Complex.im hi
      change (star (familyData t).w).im = (x : ℂ).im at hh
      simp only [Complex.star_def,Complex.conj_im,Complex.ofReal_im] at hh
      linarith [familyData_im t]

theorem family_branch_real_gt_one (t : NodeParameter) (x : ℝ)
    (hx : (familyData t).branchPolynomial.eval (x : ℂ) = 0) (h1 : 1 < x) :
    x = branchRoot t 4 ∨ x = branchRoot t 5 := by
  rcases family_branch_real_zero t x hx with ⟨i,rfl⟩ | he
  · have hh := branchRoot_bracket t i
    fin_cases i <;> norm_num [familyBranchLower,familyBranchUpper] at hh h1 ⊢
    all_goals first | exact Or.inl rfl | exact Or.inr rfl | linarith
  · obtain ⟨_,hc⟩ := familyData_ca_bounds t
    linarith
#print axioms family_branch_real_zero
end CatalanCore.Uniform.Root.G239.Curve
