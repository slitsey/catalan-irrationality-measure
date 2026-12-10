module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.CoreTransport
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PhysicalWeight
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set MeasureTheory Complex
open CatalanCore.Uniform.Decay.Machine.RH

theorem reference_path_integral (C : Curve CatalanCore.GNV.g239) (k : Fin 4)
    (a : ℝ) (p : ℕ) (hp : 0<p) (ha : k=0 ∨ k=1 → a≠0 ∧ a≠1)
    (u : ℝ → ℂ) (hu : ContinuousOn u (Icc (0:ℝ) 1))
    (hy : ∀ s∈Ioo (0:ℝ) 1,C.y k (infinityPath a (5/4) p s)=
      Source.physicalReference k (infinityPath a (5/4) p s)+(s:ℂ)^(2*p)*u s) :
    (∫ s in (0:ℝ)..1,(physicalWeight (5/4) p s*u s).re)=
      referencePotential C k (a:ℂ)-(C.l k+referenceInfinityOffset k) := by
  exact reference_path_integral_core C k a p hp ha _ (physicalWeight_continuous (5/4) p)
    (fun s hs => infinityPathDerivative_mul_power (5/4) p hp s hs) u hu hy

#print axioms reference_path_integral
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
