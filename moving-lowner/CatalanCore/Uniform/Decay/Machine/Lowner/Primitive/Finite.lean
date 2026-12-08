module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Log

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

 theorem U_continuous (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    Continuous (U ξ η charges) := by
  unfold U
  apply continuous_const.add
  induction charges with
  | nil => simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  | cons c cs ih =>
    simpa only [List.map_cons,List.sum_cons,Pi.add_apply,Pi.mul_apply] using
      ((continuous_const.fun_mul (term_continuous ξ η c.1 hη)).fun_add ih)

private theorem chargeSum_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hη : 0 < η) (ht : ∀ c ∈ charges, t ≠ c.1) :
    HasDerivAt (fun u => (charges.map fun c => c.2*term ξ η c.1 u).sum)
      ((charges.map fun c => c.2*(ell ξ η c.1 t+R ξ η c.1/R ξ η t)).sum) t := by
  induction charges with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons c cs ih =>
    have hc := (term_hasDerivAt ξ η c.1 t hη (ht c (by simp))).const_mul c.2
    have hs := ih (fun c h => ht c (by simp [h]))
    simpa only [List.map_cons,List.sum_cons,Pi.add_apply,Pi.mul_apply] using hc.fun_add hs

 theorem U_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hη : 0 < η) (ht : ∀ c ∈ charges, t ≠ c.1)
    (hbalance : radicalMoment ξ η charges = 0) :
    HasDerivAt (U ξ η charges) ((charges.map fun c => c.2*ell ξ η c.1 t).sum) t := by
  have hd := (chargeSum_hasDerivAt ξ η charges t hη ht).const_add (L ξ η charges)
  have hsplit : (charges.map fun c => c.2*(ell ξ η c.1 t+R ξ η c.1/R ξ η t)).sum =
      (charges.map fun c => c.2*ell ξ η c.1 t).sum + radicalMoment ξ η charges/R ξ η t := by
    clear hd ht hbalance
    induction charges with
    | nil => simp [radicalMoment]
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,radicalMoment] at ih ⊢
      rw [ih,add_div]
      ring
  rw [hsplit,hbalance,zero_div,add_zero] at hd
  exact hd

 theorem ell_deriv (ξ η x t : ℝ) (hη : 0 < η) (htx : t ≠ x) :
    deriv (ell ξ η x) t = R ξ η x/(R ξ η t*(t-x)) :=
  (ell_hasDerivAt ξ η x t hη htx).deriv

 theorem U_deriv (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ)
    (hη : 0 < η) (ht : ∀ c ∈ charges, t ≠ c.1)
    (hbalance : radicalMoment ξ η charges = 0) :
    deriv (U ξ η charges) t = (charges.map fun c => c.2*ell ξ η c.1 t).sum :=
  (U_hasDerivAt ξ η charges t hη ht hbalance).deriv

#print axioms U_continuous
#print axioms U_deriv

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


