module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Implicit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Polynomial

theorem two_simple_tangents (A B C : ℂ) (hA : A ≠ 0) (hD : A * C - B ^ 2 ≠ 0) :
    ∃ r s : ℂ, r ≠ s ∧ A * r ^ 2 + 2 * B * r + C = 0 ∧
      A * s ^ 2 + 2 * B * s + C = 0 ∧ A * r + B ≠ 0 ∧ A * s + B ≠ 0 := by
  let Q : ℂ[X] := Polynomial.C A * X ^ 2 + Polynomial.C (2 * B) * X + Polynomial.C C
  have hdeg : Q.degree = 2 := Polynomial.degree_quadratic hA
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q (by rw [hdeg]; norm_num)
  have hr0 : A * r ^ 2 + 2 * B * r + C = 0 := by simpa [Q, Polynomial.IsRoot.def] using hr
  have hsimple (x : ℂ) (hx : A * x ^ 2 + 2 * B * x + C = 0) : A * x + B ≠ 0 := by
    intro hd
    apply hD
    linear_combination A * hx - (A * x + B) * hd
  let s := -r - 2 * B / A
  have hsum : A * s + A * r + 2 * B = 0 := by dsimp [s]; field_simp; ring
  have hs0 : A * s ^ 2 + 2 * B * s + C = 0 := by
    linear_combination hr0 + (s - r) * hsum
  have hrs : r ≠ s := by
    intro he
    rw [← he] at hsum
    apply hsimple r hr0
    linear_combination hsum / 2
  exact ⟨r, s, hrs, hr0, hs0, hsimple r hr0, hsimple s hs0⟩

#print axioms two_simple_tangents

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
