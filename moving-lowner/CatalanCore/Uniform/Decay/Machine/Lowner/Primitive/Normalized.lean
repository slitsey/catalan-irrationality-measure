module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Second
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.EndpointValues

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


noncomputable def logarithmicSecondMoment (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun q => q.2*q.1^2*Real.log (w ξ η q.1)).sum

/-- The real trace of the tip-normalized second primitive, with C9's constant. -/
noncomputable def V (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  secondPrimitive ξ η charges (-logarithmicSecondMoment ξ η charges/2) t

 theorem V_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    HasDerivAt (V ξ η charges) (U ξ η charges t) t :=
  secondPrimitive_hasDerivAt ξ η charges _ t hη

 theorem V_deriv (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    deriv (V ξ η charges) t = U ξ η charges t :=
  (V_hasDerivAt ξ η charges t hη).deriv

 theorem V_continuous (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    Continuous (V ξ η charges) :=
  continuous_iff_continuousAt.mpr (fun t => (V_hasDerivAt ξ η charges t hη).continuousAt)

 theorem integral_U_eq_V (ξ η a b : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    (∫ t in a..b, U ξ η charges t) = V ξ η charges b-V ξ η charges a :=
  integral_U_eq_secondPrimitive ξ η a b charges _ hη

/-- Under the radical balance the real values use only endpoint logarithms. -/
theorem V_as_logs (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hR : radicalMoment ξ η charges=0) :
    V ξ η charges t = L ξ η charges*t +
      (charges.map fun q => q.2*boundaryTerm ξ η q.1 t).sum +
      radicalFirstMoment ξ η charges/2*Real.log (w ξ η t)-
      logarithmicSecondMoment ξ η charges/2 := by
  simpa only [V,sub_eq_add_neg,neg_div] using
    secondPrimitive_as_logs ξ η charges (-logarithmicSecondMoment ξ η charges/2) t hR

/-- A fixed logarithm CurveIntegral suffices for every occurrence in V. -/
theorem V_as_integrals (C : ℚ) (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hη : 0 < η) (hR : radicalMoment ξ η charges=0) :
    V ξ η charges t =
      (charges.map fun q => q.2*q.1*logarithmValue C (w ξ η q.1)).sum*t +
      (charges.map fun q => q.2*boundaryIntegralValue C ξ η q.1 t).sum +
      radicalFirstMoment ξ η charges/2*logarithmValue C (w ξ η t)-
      (charges.map fun q => q.2*q.1^2*logarithmValue C (w ξ η q.1)).sum/2 := by
  rw [V_as_logs ξ η charges t hR,L_as_integrals C ξ η charges hη,
    logarithmValue_eq C _ (w_positive ξ η t hη)]
  have hb : (charges.map fun q => q.2*boundaryIntegralValue C ξ η q.1 t).sum =
      (charges.map fun q => q.2*boundaryTerm ξ η q.1 t).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    rw [boundaryIntegralValue_eq C ξ η q.1 t hη]
  have hs : (charges.map fun q => q.2*q.1^2*logarithmValue C (w ξ η q.1)).sum =
      logarithmicSecondMoment ξ η charges := by
    unfold logarithmicSecondMoment
    apply congrArg List.sum
    apply List.map_congr_left
    intro q hq
    rw [logarithmValue_eq C _ (w_positive ξ η q.1 hη)]
  rw [hb,hs]

#print axioms V_deriv
#print axioms V_as_integrals

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive
