module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.NodeBranches
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Local

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Polynomial CatalanMeasure.Parametric

theorem analytic_distinct_derivatives {r s : ℂ → ℂ} {z : ℂ}
    (hr : AnalyticAt ℂ r z) (hs : AnalyticAt ℂ s z) (hd : deriv r z ≠ deriv s z) :
    ∀ᶠ t in 𝓝[≠] z, r t ≠ s t := by
  exact (hr.eventually_eq_or_eventually_ne hs).resolve_left (fun he => hd (Filter.EventuallyEq.deriv_eq he))

theorem quartic_roots_exhaust {P : Parameters} (d : AlgebraicData P) (z : ℂ) (r : Fin 4 → ℂ)
    (hdeg : (d.GPolynomial z).natDegree = 4) (hr : Function.Injective r)
    (hroot : ∀ i, d.G (r i) z = 0) : ∀ y : ℂ, d.G y z = 0 ↔ ∃ i, r i = y := by
  classical
  let S : Finset ℂ := Finset.univ.image r
  have hS : S.card = 4 := by rw [Finset.card_image_of_injective _ hr]; simp
  have hSn : ∀ y ∈ S, (d.GPolynomial z).eval y = 0 := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hroot i
  have hp : d.GPolynomial z ≠ 0 := by
    intro he; rw [he, natDegree_zero] at hdeg; norm_num at hdeg
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hSn (by rw [hdeg,hS]) hp
  intro y
  change (d.GPolynomial z).IsRoot y ↔ _
  rw [← mem_roots hp,heq]
  simp only [S, Finset.mem_val, Finset.mem_image, Finset.mem_univ, true_and]

#print axioms analytic_distinct_derivatives
#print axioms quartic_roots_exhaust

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
