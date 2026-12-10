module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH Filter Topology

theorem physical_sheet_sum {P : Parameters} (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P)
    {z : ℂ} (hz : 0<z.im) :
    C.y 0 z+C.y 1 z+C.y 2 z+C.y 3 z=
      ((2*(P.h0 : ℝ)-(P.q0 : ℝ))/(P.n0 : ℝ) : ℝ)/(z-1)-
        ((2*((P.n0 : ℝ)+(P.b0 : ℝ)+(P.q0 : ℝ)+(P.g0 : ℝ)+(P.h0 : ℝ))+(P.b0 : ℝ))/(P.n0 : ℝ) : ℝ)/z := by
  have hd := (((C.g_deriv 0 z hz).add (C.g_deriv 1 z hz)).add (C.g_deriv 2 z hz)).add (C.g_deriv 3 z hz)
  have he : (fun w => C.g 0 w+C.g 1 w+C.g 2 w+C.g 3 w)=ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    simpa [Fin.sum_univ_succ,add_assoc] using C.g_sum w hw.le
  have hh := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const z (0 : ℂ))
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one] at hh
  push_cast at hh ⊢
  linear_combination hh

#print axioms physical_sheet_sum
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
