module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexBoundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexReal

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
open Set

/-- Chain rule on any differentiable real parametrization of the upper cover. -/
theorem complexV_comp_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η)
    {δ : ℝ→ℂ} {dδ : ℂ} {t : ℝ} (hδ : HasDerivAt δ dδ t) (hu : 0<(δ t).im) :
    HasDerivAt (fun s => complexV ξ η charges (δ s))
      (Trace.potential ξ η charges (δ t)*(projectionDerivative η (δ t)*dδ)) t := by
  have hd := (complexV_hasDerivAt ξ η charges hη hu).scomp t hδ
  simpa only [Function.comp_def,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using hd

 theorem complexV_comp_continuousOn (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η)
    {δ : ℝ→ℂ} {s : Set ℝ} (hδ : ContinuousOn δ s)
    (hu : MapsTo δ s closedUpperPunctured) :
    ContinuousOn (fun t => complexV ξ η charges (δ t)) s :=
  (complexV_continuousOn ξ η charges hη).comp hδ hu

/-- The exact integration-by-parts primitive used by Energy.Arc. -/
theorem projectedPotential_sub_complexV_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ))
    (hη : 0<η) {δ : ℝ→ℂ} {dδ : ℂ} {t : ℝ}
    (hδ : HasDerivAt δ dδ t) (hu : 0<(δ t).im)
    (hW : HasDerivAt (fun s => Trace.potential ξ η charges (δ s)) Complex.I t) :
    HasDerivAt (fun s => CoverAux.projection ξ η (δ s)*Trace.potential ξ η charges (δ s)-
      complexV ξ η charges (δ s)) (CoverAux.projection ξ η (δ t)*Complex.I) t := by
  have hz := (projection_hasDerivAt ξ η (CoverAux.upper_ne_zero hu)).scomp t hδ
  have hv := complexV_comp_hasDerivAt ξ η charges hη hδ hu
  convert (hz.fun_mul hW).fun_sub hv using 1
  · funext s
    simp only [Function.comp_def]
  · simp only [smul_eq_mul,Function.comp_def]
    ring

 theorem complexV_tip_of_eq (ξ η : ℝ) (charges : List (ℝ × ℝ)) {δ : ℝ→ℂ} {b : ℝ}
    (hb : δ b=Complex.I) : complexV ξ η charges (δ b)=0 := by rw [hb,complexV_I]

 theorem complexV_endpoint_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0<η)
    (hm : Trace.Moments ξ η charges) {δ : ℝ→ℂ} {a J : ℝ} (ha : δ a=(w ξ η J : ℂ)) :
    (complexV ξ η charges (δ a)).re=V ξ η charges J := by
  rw [ha,complexV_real_re ξ η charges J hη hm]

#print axioms complexV_comp_hasDerivAt
#print axioms complexV_comp_continuousOn
#print axioms projectedPotential_sub_complexV_hasDerivAt
#print axioms complexV_endpoint_re
end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

