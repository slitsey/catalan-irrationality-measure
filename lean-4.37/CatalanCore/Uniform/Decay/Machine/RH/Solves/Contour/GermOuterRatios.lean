module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermOuter
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem germOuter_ratio {P : Parameters} (C : Curve P) (j : ℕ) (G H : Fin 4 → ℂ → ℂ)
    (z : ℂ) (r a : Fin 4) (v : ℂ) :
    germOuter C j H z r r*v*(germOuter C j G z a a)⁻¹ =
      Complex.exp ((P.n0*j : ℝ)*(H r z-G a z))*v*
        ((![1,freePhase C j,1,1] : Fin 4 → ℂ) r*((![1,freePhase C j,1,1] : Fin 4 → ℂ) a)⁻¹) := by
  simp [germOuter,mul_sub,Complex.exp_sub,div_eq_mul_inv]
  ring

theorem germOuter_ratio_norm {P : Parameters} (C : Curve P) (j : ℕ) (G H : Fin 4 → ℂ → ℂ)
    (z : ℂ) (r a : Fin 4) (v : ℂ) :
    ‖germOuter C j H z r r*v*(germOuter C j G z a a)⁻¹‖ =
      ‖Complex.exp ((P.n0*j : ℝ)*(H r z-G a z))*v‖ := by
  rw [germOuter_ratio]
  have hf (b : Fin 4) : ‖(![1,freePhase C j,1,1] : Fin 4 → ℂ) b‖ = 1 := by
    fin_cases b <;> simp [freePhase_norm]
  simp only [norm_mul,norm_inv,hf,inv_one,mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
