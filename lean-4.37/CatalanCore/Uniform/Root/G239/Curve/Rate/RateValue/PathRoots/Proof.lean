module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PathRoots.Labels
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
open Set Continuation

theorem marked_rate_path_roots (t : NodeParameter) (r : Fin 4 → ℂ → ℂ)
    (hr : NodePairing.MarkedEnumeration (familyData t) r) :
    ∃ R : (i : Fin 9) → RatePathRoot t i, ∀ i s, s∈Ioo (0:ℝ) 1 →
      r (ratePathSheet i) (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)=
        Source.physicalReference (ratePathSheet i)
          (infinityPath (ratePathAnchor i) (5/4) (ratePathPower i) s)+
        (s:ℂ)^(2*ratePathPower i)*(R i).value s := by
  refine ⟨fun i => (rateModel t i).toRatePathRoot,?_⟩
  intro i s hs
  simpa only [chartPhysical,RateChartModel.toRatePathRoot] using rate_all_labels t r hr i s hs
#print axioms marked_rate_path_roots
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.PathRootProof
