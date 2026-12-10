module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.CertifiedRate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.SelectedGeometry
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set

theorem selected_rate_of_chart_bounds (u : Fin 9 → ℝ → ℂ)
    (hu : ∀ i,ContinuousOn (u i) (Icc (0:ℝ) 1))
    (hy : ∀ i s,s∈Ioo (0:ℝ) 1 →
      selectedCurve.y (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
        Source.physicalReference (ratePathSheet i)
          (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)+(s:ℂ)^(2*ratePathPower i)*u i s)
    (e : Fin 9 → ℝ)
    (he : ∀ i,|ratePathIntegral u i-rateCentreApprox i-
      affineFamilyParameter selectedParameter*rateFirstApprox i|≤e i)
    (hE : (∑ i,|rateIntegralWeight i| * e i)≤(1/10000000:ℝ)) :
    (6519.75127:ℝ)*4^2≤ selectedCurve.rate := by
  obtain ⟨hr,hc,hb⟩:=selected_rate_anchors
  exact rate_from_certified_midpoints selectedCurve (ratePathIntegral u) e
    (affineFamilyParameter selectedParameter) selected_affine_position he hE
    (rate_eq_nine_integrals selectedCurve u hu hr hc hb hy)

#print axioms selected_rate_of_chart_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

