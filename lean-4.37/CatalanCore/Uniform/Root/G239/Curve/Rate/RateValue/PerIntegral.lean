module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.Direction
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.InteriorBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PerIntegral.EndpointBounds

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathRoots.Proof
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory

/-- One enclosure theorem for all nine integrals, retaining the shared first variation. -/
theorem rate_path_integral_bounds (t : NodeParameter) (i : Fin 9) (R : RatePathRoot t i) :
    |(∫ s in (0:ℝ)..1, (physicalWeight (5/4) (ratePathPower i) s*R.value s).re)-
      rateCentreApprox i-affineFamilyParameter t*rateFirstApprox i|≤rateIntegralError i := by
  by_cases hi : i.val<5
  · exact rate_path_integral_bounds_interior t i hi R
  · exact rate_path_integral_bounds_endpoints t i (by omega) R

/-- All nine chart roots exist with the physical labels of any marked enumeration. -/
theorem family_rate_path_roots (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : NodePairing.MarkedEnumeration (familyData t) r) :
    ∃ R : (i : Fin 9) → RatePathRoot t i, ∀ i s, s∈Ioo (0:ℝ) 1 →
      r (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
        Source.physicalReference (ratePathSheet i)
          (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)+
        (s:ℂ)^(2*ratePathPower i)*(R i).value s := by
  exact PathRootProof.marked_rate_path_roots t r hr

/-- Correlated main direction; the same sigma multiplies every integral. -/
theorem rate_combined_direction_bound (d : Fin 9 → ℝ)
    (hd : ∀ i, rateDirectionLower i≤d i ∧ d i≤rateDirectionUpper i) :
    |∑ i, rateIntegralWeight i*d i|≤2221347/1000000000000 := by
  exact rate_direction_sum_bounds d hd

#print axioms rate_path_integral_bounds
#print axioms rate_combined_direction_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
