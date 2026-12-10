module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Limits
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Derivative
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Normalization.Continuity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Filter Topology Set MeasureTheory Complex
open CatalanCore.Uniform.Decay.Machine.RH

theorem reference_path_integral_core (C : Curve CatalanCore.GNV.g239) (k : Fin 4)
    (a : ℝ) (p : ℕ) (hp : 0<p) (ha : k=0 ∨ k=1 → a≠0 ∧ a≠1)
    (W : ℝ → ℂ) (hW : Continuous W)
    (hwmul : ∀ s:ℝ,s≠0 → infinityPathDerivative (5/4) p s*(s:ℂ)^(2*p)=W s)
    (u : ℝ → ℂ) (hu : ContinuousOn u (Icc (0:ℝ) 1))
    (hy : ∀ s∈Ioo (0:ℝ) 1,C.y k (infinityPath a (5/4) p s)=
      Source.physicalReference k (infinityPath a (5/4) p s)+(s:ℂ)^(2*p)*u s) :
    (∫ s in (0:ℝ)..1,(W s*u s).re)=
      referencePotential C k (a:ℂ)-(C.l k+referenceInfinityOffset k) := by
  have hint : IntervalIntegrable (fun s => (W s*u s).re) volume (0:ℝ) 1 :=
    (Complex.continuous_re.comp_continuousOn (hW.continuousOn.mul hu)).intervalIntegrable_of_Icc (by norm_num)
  have hd (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
      HasDerivAt (fun r => referencePotential C k (infinityPath a (5/4) p r))
        (W s*u s).re s := by
    have hh:=referencePotential_hasDerivAt C k (infinityPath_hasDerivAt a (5/4) p (ne_of_gt hs.1))
      (infinityPath_upper a (by norm_num) p hs)
    convert hh using 1
    rw [hy s hs,add_sub_cancel_left,←mul_assoc,
      hwmul s (ne_of_gt hs.1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hd hint
    ((referencePotential_limit C k).comp (infinityPath_tendsto_infty a (by norm_num) hp))
    ((referencePotential_continuousWithin C k a ha).tendsto.comp
      (infinityPath_tendsto_end a (by norm_num) hp))

#print axioms reference_path_integral_core
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

