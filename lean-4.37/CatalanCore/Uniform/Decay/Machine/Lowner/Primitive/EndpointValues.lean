module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.CurveValues
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Integral

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

open MeasureTheory Set

noncomputable def logarithmValue (C : ℚ) (h : ℝ) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1, (logarithmIntegral C).integrand ![h] (fun _ => 0) t).re

 theorem logarithmValue_eq (C : ℚ) (h : ℝ) (hh : 0 < h) : logarithmValue C h = Real.log h := by
  exact logarithmIntegral_value C ![h] hh

noncomputable def algebraicValue (C : ℚ) (ξ η x a b : ℝ) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1, (algebraicIntegral C).integrand ![ξ,η,x,a,b]
    (algebraicBranch ![ξ,η,x,a,b]) t).re

 theorem algebraicValue_eq (C : ℚ) (ξ η x a b : ℝ) :
    algebraicValue C ξ η x a b = ∫ t in a..b, (t-x)/R ξ η t := by
  exact algebraicIntegral_value C ![ξ,η,x,a,b]

noncomputable def logarithmicArgument (ξ η x t : ℝ) : ℝ :=
  |(w ξ η t-w ξ η x)/(w ξ η t+1/w ξ η x)|

 theorem logarithmicArgument_positive (ξ η x t : ℝ) (hη : 0 < η) (ht : t ≠ x) :
    0 < logarithmicArgument ξ η x t := by
  apply abs_pos.mpr
  apply div_ne_zero
  · exact sub_ne_zero.mpr (fun h => ht (w_injective ξ η hη h))
  · exact ne_of_gt (logDen_positive ξ η x t hη)

/-- The charge value is reduced to zero before creating a logarithm integral. -/
noncomputable def termIntegralValue (C : ℚ) (ξ η x t : ℝ) : ℝ := by
  classical
  exact if t=x then 0 else (t-x)*logarithmValue C (logarithmicArgument ξ η x t)

 theorem termIntegralValue_eq (C : ℚ) (ξ η x t : ℝ) (hη : 0 < η) :
    termIntegralValue C ξ η x t = term ξ η x t := by
  classical
  by_cases ht : t=x
  · subst t
    simp [termIntegralValue,term]
  · simp only [termIntegralValue,if_neg ht]
    rw [logarithmValue_eq C _ (logarithmicArgument_positive ξ η x t hη ht)]
    rfl

noncomputable def boundaryIntegralValue (C : ℚ) (ξ η x t : ℝ) : ℝ :=
  (t-x)*termIntegralValue C ξ η x t/2

 theorem boundaryIntegralValue_eq (C : ℚ) (ξ η x t : ℝ) (hη : 0 < η) :
    boundaryIntegralValue C ξ η x t = boundaryTerm ξ η x t := by
  rw [boundaryIntegralValue,termIntegralValue_eq C ξ η x t hη]
  rfl

/-- L is a finite sum of genuine CurveIntegral logarithm values. -/
theorem L_as_integrals (C : ℚ) (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    L ξ η charges = (charges.map fun c => c.2*c.1*logarithmValue C (w ξ η c.1)).sum := by
  unfold L
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [logarithmValue_eq C _ (w_positive ξ η c.1 hη)]

 theorem U_as_integrals (C : ℚ) (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    U ξ η charges t = (charges.map fun c => c.2*c.1*logarithmValue C (w ξ η c.1)).sum +
      (charges.map fun c => c.2*termIntegralValue C ξ η c.1 t).sum := by
  unfold U
  rw [L_as_integrals C ξ η charges hη]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [termIntegralValue_eq C ξ η c.1 t hη]

/-- Every primitive integral is endpoint logarithm CurveIntegrals and one bounded
algebraic CurveIntegral for each charge. Both endpoints are real parameters. -/
theorem integral_U_as_integrals (C : ℚ) (ξ η a b : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    (∫ t in a..b, U ξ η charges t) =
      (b-a)*(charges.map fun c => c.2*c.1*logarithmValue C (w ξ η c.1)).sum +
      (charges.map fun c => c.2*(boundaryIntegralValue C ξ η c.1 b-boundaryIntegralValue C ξ η c.1 a -
        R ξ η c.1/2*algebraicValue C ξ η c.1 a b)).sum := by
  rw [integral_U ξ η a b charges hη,L_as_integrals C ξ η charges hη]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [boundaryIntegralValue_eq C ξ η c.1 b hη,boundaryIntegralValue_eq C ξ η c.1 a hη,
    algebraicValue_eq]

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
