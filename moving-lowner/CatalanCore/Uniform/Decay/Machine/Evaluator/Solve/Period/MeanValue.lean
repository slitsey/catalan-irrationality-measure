module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Solve.Scalar
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace CatalanCore.Uniform.Decay.Machine.SolveAux.Period
open CatalanCore.Uniform.Decay.CurveSign
open Set

theorem scalar_parameter_deriv {n : ℕ} (e : Scalar (n+1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => e.eval (Fin.cons s y))
      ((e.derivative 0).eval (Fin.cons t y)) t := by
  have hp : HasDerivAt (fun s : ℝ => (Fin.cons s y : Fin (n+1) → ℝ))
      (Pi.single 0 1) t := by
    apply hasDerivAt_pi.mpr
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · convert! hasDerivAt_id t using 1 <;> simp
    · simpa using hasDerivAt_const t (y k)
  simpa only [Scalar.differential_column,Function.comp_def] using
    (e.hasFDerivAt (Fin.cons t y)).comp_hasDerivAt t hp

def meanValueInterval (base slope : RatInterval) (lo hi : ℚ) : RatInterval :=
  ⟨base.lo-slope.magnitude*((hi-lo)/2),base.hi+slope.magnitude*((hi-lo)/2)⟩

theorem meanValueInterval_contains {f f' : ℝ → ℝ} {lo hi : ℚ}
    (horder : lo≤hi) (base slope : RatInterval)
    (hd : ∀ t ∈ Icc (lo : ℝ) hi, HasDerivAt f (f' t) t)
    (hb : base.Contains (f (((lo+hi)/2 : ℚ) : ℝ)))
    (hs : ∀ t ∈ Icc (lo : ℝ) hi, slope.Contains (f' t))
    (t : ℝ) (ht : t ∈ Icc (lo : ℝ) hi) :
    (meanValueInterval base slope lo hi).Contains (f t) := by
  have ho : (lo : ℝ)≤(hi : ℝ) := Rat.cast_le.mpr horder
  have hm : (((lo+hi)/2 : ℚ) : ℝ) ∈ Icc (lo : ℝ) hi := by
    push_cast
    constructor <;> linarith
  have hdist : |t-(((lo+hi)/2 : ℚ) : ℝ)| ≤ (((hi-lo)/2 : ℚ) : ℝ) := by
    apply abs_le.mpr
    push_cast
    constructor <;> linarith [ht.1,ht.2]
  have hbnd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt)
    (fun s h => show ‖f' s‖≤(slope.magnitude : ℝ) from
      by simpa only [Real.norm_eq_abs] using RatInterval.abs_le_magnitude (hs s h))
    (convex_Icc (lo : ℝ) hi) hm ht
  simp only [Real.norm_eq_abs] at hbnd
  have hn : (0 : ℝ)≤(slope.magnitude : ℝ) := Rat.cast_nonneg.mpr slope.magnitude_nonneg
  have he := hbnd.trans (mul_le_mul_of_nonneg_left hdist hn)
  have he' := abs_le.mp he
  push_cast at he'
  dsimp [RatInterval.Contains] at hb
  push_cast at hb
  constructor <;> dsimp [meanValueInterval] <;> push_cast <;> linarith [hb.1,hb.2]

#print axioms meanValueInterval_contains
end CatalanCore.Uniform.Decay.Machine.SolveAux.Period


