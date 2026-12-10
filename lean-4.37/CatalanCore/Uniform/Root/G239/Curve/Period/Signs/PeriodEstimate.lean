module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralSignSound
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.IntegralDepth
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CheckedRoot
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.SignMargin
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic Unit

theorem unit_rounding_small {n : ℕ} (hn : n≤1024) :
    (n : ℝ)/(unitScale : ℝ)≤1/100000000000000000000 := by
  have hs : (0 : ℝ)<unitScale := by exact_mod_cast unit_scale_pos
  calc
    _≤1024/(unitScale : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hn) hs.le
    _≤_ := by norm_num [unitScale]

theorem period_sign_of_checks {P : Parameters} (S : PreparedCurve P)
    (ha : (-3 : ℝ)∈S.ends.interval 1) (hb : (3 : ℝ)∈S.ends.interval 7)
    (u v : Kernel.Poly) (hub : u.bits=0) (hvb : v.bits=0)
    (hup : u.pole≤255) (hvp : v.pole≤255) (positive : Bool) (num den : ℕ)
    (hcheck : integralSignCheck unitBases 1024 u v positive num den=true)
    (hmargin : 36*(1/20000000000 : ℝ)+1/100000000000000000000<(num : ℝ)/den)
    (hu : ∀ s∈Icc (0 : ℝ) 1, ‖S.y 0 (highPath s)-seedTime unitScale u s‖≤1/20000000000)
    (hv : ∀ s∈Icc (0 : ℝ) 1, ‖S.y 2 (highPath s)-seedTime unitScale v s‖≤1/20000000000) :
    if positive then 0<S.period else S.period<0 := by
  have hc : Continuous (approximateIntegrand (seedTime unitScale u) (seedTime unitScale v)) :=
    (show Continuous highPathDeriv by unfold highPathDeriv; fun_prop).mul
      ((seedTime_continuous _ _).sub (seedTime_continuous _ _))
  have hp := period_error_of_sheets S ha hb (seedTime unitScale u) (seedTime unitScale v)
    (by norm_num : (0 : ℝ)≤1/20000000000) (hc.intervalIntegrable 0 1) hu hv
  have hi := integralSignCheck_sound unitBases 1024 (by decide) (by decide) (by decide)
    (by norm_num) u v hub hvb positive num den hcheck
  have hr := unit_rounding_small (integrandValue_length_le unitBases 1024 u v hup hvp)
  dsimp only at hi
  exact period_sign_from_error _ _ _ _ _ _ positive hp hi hr hmargin
#print axioms period_sign_of_checks
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
