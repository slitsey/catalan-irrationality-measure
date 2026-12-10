module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermLens
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
attribute [local instance] Classical.propDecidable

theorem germLens_actual (P : Parameters) (D : Lenses) (I : Fin 9) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (upper : Bool) (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) (hS : S z = Beta.sq z)
    (hρ : ρ k = if z ∈ D.left then 1 else if z ∈ D.right then k else 0)
    (hL : z ∈ D.rowLeft ↔ upper = true ∧ I = 1)
    (hLs : star z ∈ D.rowLeft ↔ upper = false ∧ I = 1)
    (hR : z ∈ D.rowRight ↔ upper = true ∧ I = 7)
    (hRs : star z ∈ D.rowRight ↔ upper = false ∧ I = 7)
    (hB : z ∈ D.column ↔ upper = true ∧ I = 4)
    (hBs : star z ∈ D.column ↔ upper = false ∧ I = 4) :
    lensMatrix P D j t k o z = germLens P I ρ S upper j t k o z := by
  cases upper <;> by_cases hI1 : I = 1 <;> by_cases hI7 : I = 7 <;> by_cases hI4 : I = 4
  all_goals simp_all [lensMatrix,germLens,germRawRow,signedOpening,rawRowWeight,Beta.z₂,Seams.columnProduct]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
