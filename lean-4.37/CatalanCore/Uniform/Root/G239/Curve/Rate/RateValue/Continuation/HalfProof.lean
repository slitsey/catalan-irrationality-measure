module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfLimits
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.HalfMiddle
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set

theorem halfReference_eq_physical (i : Fin 3) (z : ℂ) :
    halfReference i z=Source.physicalReference i.castSucc z := by
  fin_cases i <;> norm_num [halfReference,Source.physicalReference]

theorem family_half_chart_roots_proof (t : NodeParameter) : Nonempty (HalfChartRoots t) := by
  refine ⟨{
    u := halfValues t
    continuous := fun i => (halfModel t i).continuous.continuousOn
    close := ?_
    quartic := fun k s hs => (halfValues_complete t s hs).1 k
    physical_continuous := halfPhysical_continuousOn _ (fun i => (halfModel t i).continuous)
    injective := fun s hs => (halfValues_complete t s hs).2.1
    infinity := halfValues_infinity t
    unique := ?_
    middle_disc := halfValues_middle_disc t
    middle_unique := halfValues_middle_unique t
  }⟩
  · intro i s hs
    exact ((halfModel t i).close s hs).le
  · intro i s hs y hy hclose
    rw [halfPhysical_primary]
    apply (halfModel t i).physical_unique (by norm_num) (by norm_num) s hs y hy
    rw [← halfReference_eq_physical]
    exact hclose

#print axioms family_half_chart_roots_proof
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
