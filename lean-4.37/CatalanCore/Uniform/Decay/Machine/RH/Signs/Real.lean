module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set

/-- Constancy on a closed real interval requires derivatives only in its interior. -/
theorem eq_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  have hder : ∀ x ∈ interior (Icc a b), deriv f x = 0 := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hc hdiff
    (fun x hx => le_of_eq (hder x hx).symm)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) hc hdiff
    (fun x hx => le_of_eq (hder x hx))
  intro x hx
  have hab := hx.1.trans hx.2
  exact le_antisymm (ha ⟨le_rfl, hab⟩ hx hx.1) (hm ⟨le_rfl, hab⟩ hx hx.1)

end CatalanCore.Uniform.Decay.Machine.RH
