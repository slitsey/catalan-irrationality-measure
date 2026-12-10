module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.HessianBounds
public import CatalanCore.Uniform.Root.G239.Curve.NodeJacobian
public import CatalanCore.Uniform.Root.G239.Curve.NodeEquations

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric

theorem Gy_hasDerivAt_y {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    HasDerivAt (fun u => d.Gy u z) (d.Gyy y z) y := by
  simpa only [Gy,Gyy] using (d.GPolynomial z).derivative.hasDerivAt y

theorem Gy_hasDerivAt_t {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    HasDerivAt (fun u => d.Gy y u) (d.Gyt y z) z := by
  have hd : Differentiable ℂ (fun u => d.Gy y u) := by
    simp_rw [Gy_formula]
    unfold N2 N3
    fun_prop
  exact (hd z).hasDerivAt

theorem Gt_hasDerivAt_t {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    HasDerivAt (fun u => d.Gt y u) (d.Gtt y z) z := by
  have hd : Differentiable ℂ (fun u => d.Gt y u) := by
    simp_rw [Gt_polynomial]
    fun_prop
  exact (hd z).hasDerivAt

theorem second_derivatives_real {P : Parameters} (d : AlgebraicData P) (y z : ℝ) :
    (d.Gyy y z).im=0 ∧ (d.Gyt y z).im=0 ∧ (d.Gtt y z).im=0 := by
  exact ⟨real_derivative_of_real_trace (Gy_hasDerivAt_y d y z) (fun u => Gy_real d u z),
    real_derivative_of_real_trace (Gy_hasDerivAt_t d y z) (fun u => Gy_real d y u),
    real_derivative_of_real_trace (Gt_hasDerivAt_t d y z) (fun u => Gt_real d y u)⟩

theorem update_hasDerivAt (x : Fin 9 → ℝ) (j : Fin 9) :
    HasDerivAt (fun u : ℝ => Function.update x j u) (Pi.single j 1) (x j) := by
  classical
  exact hasDerivAt_update x j (x j)

theorem node_update_hasDerivAt (t : ℝ) (x : Fin 9 → ℝ) (i j : Fin 9) :
    HasDerivAt (fun u : ℝ => nodeAlgebraicValue t (Function.update x j u) i)
      (nodeAlgebraicDerivative t x (Pi.single j 1) i) (x j) := by
  have hh := (nodeAlgebraic_hasFDerivAt t (Function.update x j (x j))).comp_hasDerivAt
    (x j) (update_hasDerivAt x j)
  simp only [Function.update_eq_self] at hh
  have hi := (ContinuousLinearMap.proj i : (Fin 9 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (x j) hh
  simpa only [Function.comp_def,ContinuousLinearMap.proj_apply] using hi

theorem node_update_derivative_eq (t : ℝ) (x : Fin 9 → ℝ) (i j : Fin 9)
    (f : ℝ → ℝ) (v : ℝ)
    (he : ∀ u, nodeAlgebraicValue t (Function.update x j u) i=
      (nodeListDenominators[i.val]! : ℝ)*f u)
    (hf : HasDerivAt f v (x j)) :
    nodeAlgebraicDerivative t x (Pi.single j 1) i=(nodeListDenominators[i.val]! : ℝ)*v := by
  have hleft := node_update_hasDerivAt t x i j
  have hfun : (fun u => nodeAlgebraicValue t (Function.update x j u) i)=
      fun u => (nodeListDenominators[i.val]! : ℝ)*f u := funext he
  rw [hfun] at hleft
  exact hleft.unique (hf.const_mul _)

theorem node_value_physical (t : ℝ) (x : Fin 9 → ℝ) (i : Fin 9) :
    nodeAlgebraicValue t x i=(nodeListDenominators[i.val]! : ℝ)*
      physicalNodeValues (dataOfCoordinates (Fin.cons t x)) i := by
  rw [nodeAlgebraicValue_raw,nodePhysical_component]

theorem coordinate_hasDerivAt {f : ℂ → ℂ} {v z : ℂ} (hf : HasDerivAt f v z) :
    HasDerivAt (fun u : ℝ => f ⟨u,z.im⟩) v z.re := by
  have hz : (z.re : ℂ)+(⟨0,z.im⟩ : ℂ)=z := by apply Complex.ext <;> simp
  have hf' : HasDerivAt f v ((z.re : ℂ)+(⟨0,z.im⟩ : ℂ)) := by rw [hz]; exact hf
  have hh := (hf'.comp (z.re : ℂ) ((hasDerivAt_id (z.re : ℂ)).add_const (⟨0,z.im⟩ : ℂ))).comp_ofReal
  have he (u : ℝ) : (u : ℂ)+(⟨0,z.im⟩ : ℂ)=⟨u,z.im⟩ := by apply Complex.ext <;> simp
  simpa only [Function.comp_def,id_eq,he,mul_one] using hh

theorem coordinate_re_hasDerivAt {f : ℂ → ℂ} {v z : ℂ} (hf : HasDerivAt f v z) :
    HasDerivAt (fun u : ℝ => (f ⟨u,z.im⟩).re) v.re z.re := by
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z.re (coordinate_hasDerivAt hf)
  simpa only [Function.comp_def,Complex.reCLM_apply] using hh

theorem coordinate_im_hasDerivAt {f : ℂ → ℂ} {v z : ℂ} (hf : HasDerivAt f v z) :
    HasDerivAt (fun u : ℝ => (f ⟨u,z.im⟩).im) v.im z.re := by
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re (coordinate_hasDerivAt hf)
  simpa only [Function.comp_def,Complex.imCLM_apply] using hh

#print axioms second_derivatives_real
#print axioms node_update_derivative_eq

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
