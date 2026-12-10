module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Contour
public import CatalanCore.Uniform.Decay.Machine.Lowner.EP
public import CatalanCore.Uniform.Decay.Machine.Lowner.Assembly
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open scoped BigOperators
/-- Every moving Löwner determinant is at most its own gas, at zero leading cost. -/
theorem determinant_le_gas (D : ClassDRationalDesign) (ρ : ℝ) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ i : D.familyOf.ι,
      D.familyOf.Adm i → D.toClassDDesign.nativeScale i = n →
      ∀ z : ℂ, ‖z - (D.centre : ℂ)‖ ≤ Real.exp (-ρ * (n : ℝ)) →
        ‖(((D.familyOf.Q i).map (algebraMap ℚ ℂ)).eval z)‖ ≤
          Real.exp (ε * (n : ℝ) ^ 2) * (ep D).Z (resolve D (pt 0)) (fun _ => Γ) (N D (mode D i)) 1 n ρ := by
  have hΓ' : AllowedContour D (resolve D (pt 0)) Γ := by
    simpa only [AllowedContour,resolve_crossing] using hΓ
  obtain ⟨U,hU⟩ := hΓ'.exists_orientedArc
  subst Γ
  intro ε hε
  filter_upwards [oriented_determinant_le_gas D (pt 0) U hΓ' ρ hε]
    with n hn i hi hs z hz
  have hb := hn i hi hs (z-(D.centre : ℂ)) hz
  have he : (D.centre : ℂ)+(z-(D.centre : ℂ))=z := by ring
  simpa only [he,Polynomial.aeval_def,Polynomial.eval_map] using hb

#print axioms determinant_le_gas
end CatalanCore.Uniform.Decay.Machine.Lowner



