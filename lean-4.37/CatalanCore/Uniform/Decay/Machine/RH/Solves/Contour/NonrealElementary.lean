module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Nonreal
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SeamAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

/-- A single small elementary opening, including its inverse, supplies an off-real chart. -/
noncomputable def local_nonreal_elementary {P : Parameters} (C : Curve P) (δ : ℝ) (D : Lenses)
    (U : Set ℂ) (hU : IsOpen U) (hUnr : U ⊆ {z : ℂ | z.im ≠ 0}) (hUi : U ∉ cobounded ℂ)
    (F : ℕ → ℂ → ℂ → Offset P → ℂ → Mat)
    (hFu : ∀ j t k o z, z ∈ U → IsUnit (F j t k o z))
    (hFh : ∀ j t k o, DifferentiableOn ℂ (F j t k o) U)
    (a b : Fin 4) (hab : a ≠ b) (v : ℕ → ℂ → ℂ → Offset P → ℂ → ℂ)
    (hform : ∀ j t k o z, z ∈ U → normalizedFrame P C D F j t k o z = 1+single a b (v j t k o z))
    (hsmall : ∀ K : Set ℂ, IsCompact K → K ⊆ U \ marked C →
      ∀ ε > 0, ∀ᶠ j : ℕ in atTop, ∀ t : ℂ, ‖t‖ = 1 → ∀ k : ℂ, ‖k‖ ≤ Real.exp (-δ*j) →
      ∀ o z, z ∈ K → z.im ≠ 0 → ‖v j t k o z‖ ≤ ε) : Local P C δ D U := by
  apply local_nonreal_limit C δ D U hU hUnr hUi F hFu hFh
  · intro K hK hKU ε hε
    filter_upwards [hsmall K hK hKU (ε/4) (by positivity)] with j hj
    intro t ht k hk o z hz him
    rw [hform j t k o z (hKU hz).1,add_sub_cancel_left]
    exact (Seams.norm_single_le a b _).trans (by have h := hj t ht k hk o z hz him; linarith)
  · intro K hK hKU ε hε
    filter_upwards [hsmall K hK hKU (ε/4) (by positivity)] with j hj
    intro t ht k hk o z hz him
    rw [hform j t k o z (hKU hz).1,Seams.elementary_inverse a b hab,add_sub_cancel_left]
    apply (Seams.norm_single_le a b _).trans
    rw [norm_neg]
    have h := hj t ht k hk o z hz him
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
