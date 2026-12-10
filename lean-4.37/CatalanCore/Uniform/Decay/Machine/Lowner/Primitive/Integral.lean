module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Finite
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open MeasureTheory Filter Topology

/-- The integration-by-parts boundary expression, including its value zero at the charge. -/
noncomputable def boundaryTerm (ξ η x t : ℝ) : ℝ := (t-x)*term ξ η x t/2

private theorem boundaryTerm_hasDerivAt_charge (ξ η x : ℝ) (hη : 0 < η) :
    HasDerivAt (boundaryTerm ξ η x) 0 x := by
  have hterm0 : term ξ η x x = 0 := by simp [term]
  have he : slope (boundaryTerm ξ η x) x = fun t => term ξ η x t/2 := by
    funext t
    by_cases ht : t=x
    · subst t
      simp [hterm0]
    · rw [slope_def_field]
      unfold boundaryTerm
      simp only [sub_self,zero_mul,zero_div,sub_zero]
      field_simp [sub_ne_zero.mpr ht]
      <;> ring
  rw [hasDerivAt_iff_tendsto_slope,he]
  have hc : Tendsto (fun t => term ξ η x t/2) (𝓝[≠] x) (𝓝 (term ξ η x x/2)) := ((term_continuous ξ η x hη).continuousAt.tendsto.div_const 2).mono_left nhdsWithin_le_nhds
  simpa only [hterm0,zero_div] using hc

 theorem boundaryTerm_hasDerivAt (ξ η x t : ℝ) (hη : 0 < η) :
    HasDerivAt (boundaryTerm ξ η x)
      (term ξ η x t+R ξ η x/2*((t-x)/R ξ η t)) t := by
  by_cases ht : t=x
  · subst t
    simpa [term] using boundaryTerm_hasDerivAt_charge ξ η x hη
  · have hs : HasDerivAt (fun u : ℝ => u-x) 1 t := (hasDerivAt_id t).sub_const x
    have hd := (hs.mul (term_hasDerivAt ξ η x t hη ht)).div_const 2
    convert hd using 1
    · funext u
      simp only [boundaryTerm,Pi.mul_apply]
    · unfold term
      field_simp [ne_of_gt (R_positive ξ η t hη)]
      <;> ring

 theorem algebraicIntegrand_continuous (ξ η x : ℝ) (hη : 0 < η) :
    Continuous (fun t => (t-x)/R ξ η t) :=
  (continuous_id.sub continuous_const).div (R_continuous ξ η)
    (fun t => ne_of_gt (R_positive ξ η t hη))

/-- Integration by parts is valid for every oriented interval, even through the charge. -/
theorem integral_term (ξ η x a b : ℝ) (hη : 0 < η) :
    (∫ t in a..b, term ξ η x t) = boundaryTerm ξ η x b-boundaryTerm ξ η x a -
      R ξ η x/2*(∫ t in a..b, (t-x)/R ξ η t) := by
  have ht : IntervalIntegrable (term ξ η x) volume a b := (term_continuous ξ η x hη).intervalIntegrable a b
  have ha : IntervalIntegrable (fun t => (t-x)/R ξ η t) volume a b := (algebraicIntegrand_continuous ξ η x hη).intervalIntegrable a b
  have hs := ht.add (ha.const_mul (R ξ η x/2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => boundaryTerm_hasDerivAt ξ η x t hη) hs
  rw [intervalIntegral.integral_add ht (ha.const_mul (R ξ η x/2)),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private theorem chargeTrace_continuous (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    Continuous (fun t => (charges.map fun c => c.2*term ξ η c.1 t).sum) := by
  induction charges with
  | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons c cs ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (continuous_const.fun_mul (term_continuous ξ η c.1 hη)).fun_add ih

private theorem integral_chargeTrace (ξ η a b : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    (∫ t in a..b, (charges.map fun c => c.2*term ξ η c.1 t).sum) =
      (charges.map fun c => c.2*(boundaryTerm ξ η c.1 b-boundaryTerm ξ η c.1 a -
        R ξ η c.1/2*(∫ t in a..b, (t-c.1)/R ξ η t))).sum := by
  induction charges with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [intervalIntegral.integral_add
      (((term_continuous ξ η c.1 hη).intervalIntegrable a b).const_mul c.2)
      ((chargeTrace_continuous ξ η cs hη).intervalIntegrable a b),
      intervalIntegral.integral_const_mul,integral_term ξ η c.1 a b hη,ih]

 theorem integral_U (ξ η a b : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    (∫ t in a..b, U ξ η charges t) = (b-a)*L ξ η charges +
      (charges.map fun c => c.2*(boundaryTerm ξ η c.1 b-boundaryTerm ξ η c.1 a -
        R ξ η c.1/2*(∫ t in a..b, (t-c.1)/R ξ η t))).sum := by
  unfold U
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((chargeTrace_continuous ξ η charges hη).intervalIntegrable a b),
    intervalIntegral.integral_const,integral_chargeTrace ξ η a b charges hη]
  rfl

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


