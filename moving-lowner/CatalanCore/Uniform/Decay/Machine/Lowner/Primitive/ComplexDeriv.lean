module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.ComplexDefs

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

/-- Local derivative calculation following Trace.Analytic, avoiding its in-progress analytic interface. -/
private theorem logarithmRatio_hasDerivAt (ξ η x : ℝ) (hη : 0 < η) {v : ℂ} (hv : 0<v.im) :
    HasDerivAt (fun u => Complex.log (Trace.ratio ξ η x u))
      (((w ξ η x : ℂ)+(w ξ η x : ℂ)⁻¹)/
        ((v-(w ξ η x : ℂ))*(v+(w ξ η x : ℂ)⁻¹))) v := by
  have ha : (w ξ η x : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (w_positive ξ η x hη))
  have hd := Trace.ratio_den_ne_zero ξ η x hv
  have hn : v-(w ξ η x : ℂ)≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    exact (ne_of_gt hv) hi
  have hq := (((hasDerivAt_id v).sub_const (w ξ η x : ℂ)).fun_div
    ((hasDerivAt_id v).add_const (w ξ η x : ℂ)⁻¹) hd).clog
    (Trace.ratio_mem_slitPlane ξ η x hη hv)
  convert hq using 1
  · funext u
    simp only [Trace.ratio,id_eq]
  · simp only [id_eq,one_mul,mul_one]
    field_simp [ha,hn,hd]
    <;> ring

private theorem secondTerm_correction (ξ η x : ℝ) (hη : 0 < η) {v : ℂ}
    (hv : 0 < v.im) :
    (CoverAux.projection ξ η v-(x : ℂ))^2/2 *
      (((w ξ η x : ℂ)+(w ξ η x : ℂ)⁻¹)/
        ((v-(w ξ η x : ℂ))*(v+(w ξ η x : ℂ)⁻¹))) -
      (R ξ η x : ℂ)/2*(((η/2 : ℝ) : ℂ)*(1-v⁻¹^2)+((ξ-x : ℝ) : ℂ)/v) = 0 := by
  have hv0 := CoverAux.upper_ne_zero hv
  have ha : (w ξ η x : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (w_positive ξ η x hη))
  have hn : v-(w ξ η x : ℂ)≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at hi
    exact (ne_of_gt hv) hi
  have ha : (w ξ η x : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (w_positive ξ η x hη))
  have hd := Trace.ratio_den_ne_zero ξ η x hv
  have hp : 1+(w ξ η x : ℂ)*v≠0 := by
    convert mul_ne_zero ha hd using 1 <;> field_simp [ha] <;> ring
  have hx := (Trace.projection_real_coordinate ξ η x hη).symm
  have hr := (tipRoot_real_coordinate ξ η x hη).symm
  push_cast
  rw [hx,hr]
  unfold CoverAux.projection CoverAux.tipRoot
  push_cast
  field_simp [hv0,ha,hn,hd,hp]
  all_goals ring_nf
  all_goals field_simp [hp]
  all_goals ring

 theorem complexSecondTerm_hasDerivAt (ξ η x : ℝ) (hη : 0 < η) {v : ℂ}
    (hv : 0 < v.im) :
    HasDerivAt (complexSecondTerm ξ η x)
      ((CoverAux.projection ξ η v-(x : ℂ))*Complex.log (Trace.ratio ξ η x v)*
        projectionDerivative η v) v := by
  have hv0 := CoverAux.upper_ne_zero hv
  have hz := projection_hasDerivAt ξ η hv0
  have hs := tipRoot_hasDerivAt η hv0
  have hl := logarithmRatio_hasDerivAt ξ η x hη hv
  have hwlog := (hasDerivAt_id v).clog
    (Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hv)))
  have hd := ((((hz.sub_const (x : ℂ)).pow 2).div_const 2).fun_mul hl).fun_sub
    ((hs.fun_add (hwlog.const_mul ((ξ-x : ℝ) : ℂ))).const_mul ((R ξ η x : ℂ)/2))
  convert hd using 1
  · funext u
    simp [complexSecondTerm]
  · have hc := secondTerm_correction ξ η x hη hv
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,one_div,Pi.pow_apply,id_eq] at *
    linear_combination -hc

private theorem complexTrace_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ))
    (hη : 0 < η) {v : ℂ} (hv : 0 < v.im) :
    HasDerivAt (fun u => (charges.map fun q => (q.2 : ℂ)*complexSecondTerm ξ η q.1 u).sum)
      ((charges.map fun q => (q.2 : ℂ)*(CoverAux.projection ξ η v-(q.1 : ℂ))*
        Complex.log (Trace.ratio ξ η q.1 v)).sum*projectionDerivative η v) v := by
  induction charges with
  | nil => simpa using hasDerivAt_const v (0 : ℂ)
  | cons q qs ih =>
    have hd := ((complexSecondTerm_hasDerivAt ξ η q.1 hη hv).const_mul (q.2 : ℂ)).fun_add ih
    simpa only [List.map_cons,List.sum_cons,add_mul,mul_assoc] using hd

 theorem complexV_hasDerivAt (ξ η : ℝ) (charges : List (ℝ × ℝ))
    (hη : 0 < η) {v : ℂ} (hv : 0 < v.im) :
    HasDerivAt (complexV ξ η charges)
      (Trace.potential ξ η charges v*projectionDerivative η v) v := by
  have hz := projection_hasDerivAt ξ η (CoverAux.upper_ne_zero hv)
  have hd := ((((hz.pow 2).const_mul ((Real.pi : ℂ)*Complex.I/2)).fun_add
    (hz.const_mul (Trace.constant ξ η charges))).fun_add
    (complexTrace_hasDerivAt ξ η charges hη hv)).sub_const
    (complexUnmarked ξ η charges Complex.I)
  convert hd using 1
  · funext u
    simp only [complexV,complexUnmarked,Pi.pow_apply]
  · unfold Trace.potential
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one]
    ring

 theorem complexV_continuousAt (ξ η : ℝ) (charges : List (ℝ × ℝ))
    (hη : 0 < η) {v : ℂ} (hv : 0 < v.im) : ContinuousAt (complexV ξ η charges) v :=
  (complexV_hasDerivAt ξ η charges hη hv).continuousAt

#print axioms complexV_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


