module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Reflection

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

theorem reflectLeg_image (L : AnalyticLeg) (V : Set ℂ) :
    (reflectLeg L).γ '' (conj ⁻¹' V) = conj ⁻¹' (L.γ '' V) := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨conj τ, hτ, by simp [reflectLeg, conjugateFunction, Function.comp_def]⟩
  · rintro ⟨τ, hτ, he⟩
    refine ⟨conj τ, by simpa using hτ, ?_⟩
    simpa [reflectLeg, conjugateFunction, Function.comp_def] using congrArg conj he

/-- Conjugation exchanges the Plemelj sides and preserves the real signed density. -/
theorem gJump_reflect {L : AnalyticLeg} {h G : ℂ → ℂ} {t : ℝ}
    (hj : GJump L h G t) :
    GJump (reflectLeg L) (conjugateFunction h) (conjugateFunction G) t := by
  obtain ⟨V,hV,ht,hVW,hd,Gp,Gm,hGp,hGm,hp,hm,hjump⟩ := hj
  have ho := image_open_of_deriv hV hVW hd
  have hhol (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (L.γ '' V)) :
      DifferentiableOn ℂ (conjugateFunction F) ((reflectLeg L).γ '' (conj ⁻¹' V)) := by
    rw [reflectLeg_image]
    exact conjugateFunction_differentiableOn ho hF
  refine ⟨conj ⁻¹' V, hV.preimage Complex.continuous_conj, by simpa using ht,
    (fun τ hτ => hVW hτ), ?_, conjugateFunction Gm, conjugateFunction Gp,
    hhol Gm hGm, hhol Gp hGp, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [reflectLeg_deriv]
    simpa using hd (conj τ) hτ
  · intro τ hτ hi
    have hh := congrArg conj (hm (conj τ) hτ (by change -τ.im < 0; linarith))
    simpa [reflectLeg, conjugateFunction, Function.comp_def] using hh
  · intro τ hτ hi
    have hh := congrArg conj (hp (conj τ) hτ (by change 0 < -τ.im; linarith))
    simpa [reflectLeg, conjugateFunction, Function.comp_def] using hh
  · intro τ hτ
    have hh := congrArg conj (hjump (conj τ) hτ)
    simp only [map_sub, map_neg, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat] at hh
    rw [reflectLeg_deriv]
    simp only [conjugateFunction, reflectLeg, Function.comp_def, Complex.conj_conj]
    change conj (Gm (L.γ (conj τ))) - conj (Gp (L.γ (conj τ))) =
      -(2 * (Real.pi : ℂ) * I) * (conj (h (conj τ)) / conj (deriv L.γ (conj τ)))
    linear_combination -hh

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.gJump_reflect
