module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealJump

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open scoped ComplexConjugate

/-- Analytic variable real density gives the exact Plemelj jump. The density
is expressed in the leg parameter, so quadratic endpoint charts are allowed. -/
theorem real_leg_jump_of_extension (L : AnalyticLeg) {h E G : ℂ → ℂ} {V U : Set ℂ}
    (hV : IsOpen V) (hconn : IsPreconnected V) (hVW : V ⊆ L.W)
    (hd : ∀ τ ∈ V, deriv L.γ τ ≠ 0) (hh : DifferentiableOn ℂ h L.W)
    (hU : IsOpen U) (hE : DifferentiableOn ℂ E U)
    (himage : L.γ '' V ⊆ U) (hcimage : L.γ '' V ⊆ conj ⁻¹' U)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (htV : (t : ℂ) ∈ V)
    (hp : ∀ τ ∈ V, 0 < τ.im → G (L.γ τ) = E (L.γ τ)-(Real.pi : ℂ)*I)
    (hm : ∀ τ ∈ V, τ.im < 0 → G (L.γ τ) = conjugateFunction E (L.γ τ)+(Real.pi : ℂ)*I)
    (hreal : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ V → conj (L.γ (r : ℂ)) = L.γ (r : ℂ))
    (hdreal : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ V → (h (r : ℂ)/deriv L.γ (r : ℂ)).im = 0)
    (htrace : ∀ r ∈ Ioo (0 : ℝ) 1, (r : ℂ) ∈ V →
      (E (L.γ (r : ℂ))).im = Real.pi*(1-(h (r : ℂ)/deriv L.γ (r : ℂ)).re)) :
    GJump L h G t := by
  let Gp : ℂ → ℂ := fun z => E z-(Real.pi : ℂ)*I
  let Gm : ℂ → ℂ := fun z => conjugateFunction E z+(Real.pi : ℂ)*I
  have hGp : DifferentiableOn ℂ Gp (L.γ '' V) := (hE.mono himage).sub_const _
  have hGm : DifferentiableOn ℂ Gm (L.γ '' V) :=
    ((conjugateFunction_differentiableOn hU hE).mono hcimage).add_const _
  have hopen := image_open_of_deriv hV hVW hd
  have hγ := L.analyticOnNhd.mono hVW
  have hf : AnalyticOnNhd ℂ (fun τ => Gp (L.γ τ)-Gm (L.γ τ)) V :=
    ((hGp.analyticOnNhd hopen).comp hγ (fun τ hτ => ⟨τ,hτ,rfl⟩)).sub
      ((hGm.analyticOnNhd hopen).comp hγ (fun τ hτ => ⟨τ,hτ,rfl⟩))
  have hq : AnalyticOnNhd ℂ (fun τ => -(2*(Real.pi : ℂ)*I)*(h τ/deriv L.γ τ)) V :=
    analyticOnNhd_const.mul (((hh.analyticOnNhd L.isOpen_W).mono hVW).div
      (L.analyticOnNhd.deriv.mono hVW) hd)
  have heq := analytic_eq_on_real_interval hV hconn hf hq ht htV (by
    intro r hr hrV
    have hi := htrace r hr hrV
    have hdI := hdreal r hr hrV
    dsimp only [Gp,Gm,conjugateFunction,Function.comp_def]
    rw [hreal r hr hrV]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hdI] <;> nlinarith)
  exact ⟨V,hV,htV,hVW,hd,Gp,Gm,hGp,hGm,hp,hm,(fun τ hτ => heq hτ)⟩

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.real_leg_jump_of_extension
