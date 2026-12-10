module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Quadratic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

theorem two_distinct_nonzero_quadratic_roots (A B C : ℂ) (hA : A ≠ 0) (hC : C ≠ 0)
    (hD : B^2-4*A*C ≠ 0) :
    ∃ r s : ℂ, r ≠ s ∧ r ≠ 0 ∧ s ≠ 0 ∧ A*r^2+B*r+C=0 ∧ A*s^2+B*s+C=0 := by
  have hD' : A*C-(B/2)^2 ≠ 0 := by
    intro he
    apply hD
    linear_combination -4*he
  obtain ⟨r,s,hrs,hr,hs,_,_⟩ := two_simple_tangents A (B/2) C hA hD'
  have hr0 : A*r^2+B*r+C=0 := by linear_combination hr
  have hs0 : A*s^2+B*s+C=0 := by linear_combination hs
  refine ⟨r,s,hrs,?_,?_,hr0,hs0⟩
  · intro he; subst r; apply hC; simpa using hr0
  · intro he; subst s; apply hC; simpa using hs0

#print axioms two_distinct_nonzero_quadratic_roots

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

