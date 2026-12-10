module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.Transport
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open scoped Topology
open Bornology Set Filter MeasureTheory CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

/-- The logarithmic coefficient at infinity of a normalized primitive. -/
def infinityCoefficient (k : Fin 4) : ℂ := (![1, 0, 0, -1] : Fin 4 → ℂ) k

/-- Transport a regularized primitive along a finite part of an upper path. -/
theorem regularized_path_integral {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    (γ γ' : ℝ → ℂ) (a b : ℝ)
    (hu : ∀ t ∈ uIcc a b, 0 < (γ t).im)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t => γ' t *
      (correctedSheet P C.y k (γ t)-infinityCoefficient k/γ t)) volume a b) :
    (∫ t in a..b, γ' t *
      (correctedSheet P C.y k (γ t)-infinityCoefficient k/γ t)) =
      (C.g k (γ b)-infinityCoefficient k*Complex.log (γ b))-
      (C.g k (γ a)-infinityCoefficient k*Complex.log (γ a)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hint
  intro t ht
  have hg := (C.g_deriv k (γ t) (hu t ht)).scomp t (hd t ht)
  have hl := ((hd t ht).clog_real
    (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt (hu t ht))))).const_mul
    (infinityCoefficient k)
  convert hg.sub hl using 1 <;> first | rfl | (simp only [smul_eq_mul, correctedSheet, div_eq_mul_inv]; ring)

/-- Infinity constants are limits of direct regularized path integrals. -/
theorem regularized_path_limit {P : Parameters}
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve P) (k : Fin 4)
    (γ γ' : ℝ → ℂ) (a : ℝ)
    (hu : ∀ t, 0 < (γ t).im)
    (hd : ∀ t, HasDerivAt γ (γ' t) t)
    (hinfty : Tendsto γ atTop (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}))
    (hint : ∀ b, IntervalIntegrable (fun t => γ' t *
      (correctedSheet P C.y k (γ t)-infinityCoefficient k/γ t)) volume a b) :
    Tendsto (fun b => ∫ t in a..b, γ' t *
      (correctedSheet P C.y k (γ t)-infinityCoefficient k/γ t)) atTop
      (𝓝 ((C.l k : ℂ)-(C.g k (γ a)-infinityCoefficient k*Complex.log (γ a)))) := by
  have hh := ((C.g_infty k).comp hinfty).sub_const
    (C.g k (γ a)-infinityCoefficient k*Complex.log (γ a))
  convert hh using 1
  funext b
  exact regularized_path_integral C k γ γ' a b (fun t _ => hu t)
    (fun t _ => hd t) (hint b)

#print axioms regularized_path_integral
#print axioms regularized_path_limit
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


