module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Normalized
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Ratio
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Real

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

/-- Derivative of the cover projection. -/
noncomputable def projectionDerivative (η : ℝ) (v : ℂ) : ℂ :=
  ((η/2 : ℝ) : ℂ)*(1+v⁻¹^2)

noncomputable def complexSecondTerm (ξ η x : ℝ) (v : ℂ) : ℂ :=
  (CoverAux.projection ξ η v-(x : ℂ))^2/2*Complex.log (Trace.ratio ξ η x v)-
  (R ξ η x : ℂ)/2*(CoverAux.tipRoot η v+((ξ-x : ℝ) : ℂ)*Complex.log v)

/-- An explicit primitive before the tip marking. -/
noncomputable def complexUnmarked (ξ η : ℝ) (charges : List (ℝ × ℝ)) (v : ℂ) : ℂ :=
  (Real.pi : ℂ)*Complex.I/2*(CoverAux.projection ξ η v)^2 +
  Trace.constant ξ η charges*CoverAux.projection ξ η v +
  (charges.map fun q => (q.2 : ℂ)*complexSecondTerm ξ η q.1 v).sum

/-- The additive complex constant is fixed exactly by evaluation at the tip. -/
noncomputable def complexV (ξ η : ℝ) (charges : List (ℝ × ℝ)) (v : ℂ) : ℂ :=
  complexUnmarked ξ η charges v-complexUnmarked ξ η charges Complex.I

@[simp] theorem complexV_I (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    complexV ξ η charges Complex.I=0 := sub_self _

 theorem tipRoot_real_coordinate (ξ η t : ℝ) (hη : 0 < η) :
    CoverAux.tipRoot η (w ξ η t : ℂ) = (R ξ η t : ℂ) := by
  unfold CoverAux.tipRoot
  rw [← Complex.ofReal_inv,← Complex.ofReal_add,w_add_inv ξ η t hη]
  push_cast
  field_simp [ne_of_gt hη]
  <;> ring

 theorem projection_hasDerivAt (ξ η : ℝ) {v : ℂ} (hv : v≠0) :
    HasDerivAt (CoverAux.projection ξ η) (projectionDerivative η v) v := by
  have hd := (((hasDerivAt_id v).fun_sub ((hasDerivAt_id v).inv hv)).const_mul
    ((η/2 : ℝ) : ℂ)).const_add (ξ : ℂ)
  convert hd using 1
  · funext u
    simp [CoverAux.projection]
  · simp [projectionDerivative,inv_pow,div_eq_mul_inv]

 theorem tipRoot_hasDerivAt (η : ℝ) {v : ℂ} (hv : v≠0) :
    HasDerivAt (CoverAux.tipRoot η) (((η/2 : ℝ) : ℂ)*(1-v⁻¹^2)) v := by
  have hd := ((hasDerivAt_id v).fun_add ((hasDerivAt_id v).inv hv)).const_mul
    ((η/2 : ℝ) : ℂ)
  convert hd using 1
  · funext u
    simp [CoverAux.tipRoot]
  · simp [inv_pow,div_eq_mul_inv,sub_eq_add_neg]

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


