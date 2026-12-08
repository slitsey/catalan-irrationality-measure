module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Integral

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

 theorem log_w_hasDerivAt (ξ η t : ℝ) (hη : 0 < η) :
    HasDerivAt (fun u => Real.log (w ξ η u)) (1/R ξ η t) t := by
  have hd := (w_hasDerivAt ξ η t hη).log (ne_of_gt (w_positive ξ η t hη))
  convert hd using 1
  field_simp [ne_of_gt (w_positive ξ η t hη),ne_of_gt (R_positive ξ η t hη)]
  <;> ring

noncomputable def algebraicPrimitive (ξ η x t : ℝ) : ℝ :=
  R ξ η t+(ξ-x)*Real.log (w ξ η t)

 theorem algebraicPrimitive_hasDerivAt (ξ η x t : ℝ) (hη : 0 < η) :
    HasDerivAt (algebraicPrimitive ξ η x) ((t-x)/R ξ η t) t := by
  have hd := (R_hasDerivAt ξ η t hη).add ((log_w_hasDerivAt ξ η t hη).const_mul (ξ-x))
  convert hd using 1
  · funext u
    simp only [algebraicPrimitive,Pi.add_apply]
  · field_simp [ne_of_gt (R_positive ξ η t hη)]
    <;> ring

noncomputable def secondTerm (ξ η x t : ℝ) : ℝ :=
  boundaryTerm ξ η x t-R ξ η x/2*algebraicPrimitive ξ η x t

 theorem secondTerm_hasDerivAt (ξ η x t : ℝ) (hη : 0 < η) :
    HasDerivAt (secondTerm ξ η x) (term ξ η x t) t := by
  have hd := (boundaryTerm_hasDerivAt ξ η x t hη).fun_sub
    ((algebraicPrimitive_hasDerivAt ξ η x t hη).const_mul (R ξ η x/2))
  change HasDerivAt (fun u => boundaryTerm ξ η x u-R ξ η x/2*algebraicPrimitive ξ η x u)
    (term ξ η x t) t
  simpa only [Pi.sub_apply,add_sub_cancel_right] using hd

/-- C8's real second primitive before fixing its additive constant at the complex tip. -/
noncomputable def secondPrimitive (ξ η : ℝ) (charges : List (ℝ × ℝ)) (c t : ℝ) : ℝ :=
  L ξ η charges*t+(charges.map fun q => q.2*secondTerm ξ η q.1 t).sum+c

private theorem secondTrace_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    HasDerivAt (fun u => (charges.map fun q => q.2*secondTerm ξ η q.1 u).sum)
      (charges.map fun q => q.2*term ξ η q.1 t).sum t := by
  induction charges with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons q qs ih =>
    simpa only [List.map_cons,List.sum_cons,Pi.add_apply] using
      ((secondTerm_hasDerivAt ξ η q.1 t hη).const_mul q.2).fun_add ih

 theorem secondPrimitive_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (c t : ℝ) (hη : 0 < η) :
    HasDerivAt (secondPrimitive ξ η charges c) (U ξ η charges t) t := by
  have hlin : HasDerivAt (fun u : ℝ => L ξ η charges*u) (L ξ η charges) t := by
    simpa using (hasDerivAt_id t).const_mul (L ξ η charges)
  have hd := (hlin.add (secondTrace_hasDerivAt ξ η charges t hη)).add_const c
  change HasDerivAt (fun u => L ξ η charges*u+(charges.map fun q => q.2*secondTerm ξ η q.1 u).sum+c)
    (U ξ η charges t) t
  simpa only [U,Pi.add_apply] using hd

 theorem integral_U_eq_secondPrimitive (ξ η a b : ℝ) (charges : List (ℝ × ℝ)) (c : ℝ) (hη : 0 < η) :
    (∫ t in a..b, U ξ η charges t) = secondPrimitive ξ η charges c b-secondPrimitive ξ η charges c a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => secondPrimitive_hasDerivAt ξ η charges c t hη)
    ((U_continuous ξ η charges hη).intervalIntegrable a b)

noncomputable def radicalFirstMoment (ξ η : ℝ) (charges : List (ℝ × ℝ)) : ℝ :=
  (charges.map fun q => q.2*q.1*R ξ η q.1).sum

 theorem secondPrimitive_as_logs (ξ η : ℝ) (charges : List (ℝ × ℝ)) (c t : ℝ)
    (hR : radicalMoment ξ η charges=0) :
    secondPrimitive ξ η charges c t = L ξ η charges*t +
      (charges.map fun q => q.2*boundaryTerm ξ η q.1 t).sum +
      radicalFirstMoment ξ η charges/2*Real.log (w ξ η t)+c := by
  have hs : (charges.map fun q => q.2*secondTerm ξ η q.1 t).sum =
      (charges.map fun q => q.2*boundaryTerm ξ η q.1 t).sum -
        R ξ η t/2*radicalMoment ξ η charges -
        Real.log (w ξ η t)/2*(ξ*radicalMoment ξ η charges-radicalFirstMoment ξ η charges) := by
    clear hR
    induction charges with
    | nil => simp [radicalMoment,radicalFirstMoment]
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,radicalMoment,radicalFirstMoment,secondTerm,algebraicPrimitive] at ih ⊢
      rw [ih]
      ring
  unfold secondPrimitive
  rw [hs,hR]
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

