module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodeFactorDerivative
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodeSheetDerivative
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Root.G239.Curve

theorem cubic_factor_to_quadratic (f : ℂ → ℂ) (u : ℝ → ℂ) (a b : ℝ) (w d : ℂ)
    (hf : HasDerivAt f d w) (hu : ContinuousAt u (1/2))
    (he : ∀ s ∈ Ioo (0 : ℝ) 1,
      f (cubicPath w s)=f w+((s-1/2 : ℝ) : ℂ)*u s) :
    (-8/5-(11/10 : ℂ)*Complex.I)*nodeSheetQuotient f a b w (1/2)=
      ((b-a : ℝ) : ℂ)*u (1/2) := by
  have hhalf : cubicPath w (1/2)=w := by
    have hh := cubicPath_factor w (1/2)
    exact sub_eq_zero.mp (by simpa using hh)
  have hc : HasDerivAt (fun s => f (cubicPath w s))
      ((-8/5-(11/10 : ℂ)*Complex.I)*d) (1/2) := by
    have hfc : HasDerivAt f d (cubicPath w (1/2)) := by simpa only [hhalf] using hf
    convert (hfc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (1/2)
      (cubicPath_hasDerivAt w (1/2)) using 1 <;>
      first | rfl | simp [cubicDerivative,mul_comm]
  have hold : u (1/2)=(-8/5-(11/10 : ℂ)*Complex.I)*d := by
    apply node_factor_derivative (fun s => f (cubicPath w s)) u (1/2) _ hc hu
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ)<1/2) (by norm_num : (1/2 : ℝ)<1)] with s hs
    simpa only [hhalf] using he s hs
  rw [nodeSheetQuotient_half_derivative f a b w d hf,hold]
  ring

#print axioms cubic_factor_to_quadratic
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
