module

public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.NodeColumns

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof

open Polynomial AlgebraicData CatalanMeasure.Parametric

theorem node_real_yy_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 4 1) 1=(nodeListDenominators[1]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyy (x 4) (x 3)).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 1 4 (fun u => (d.Gy u d.ca).re)
  · intro u; rw [node_value_physical]; rfl
  · exact (Gy_hasDerivAt_y d d.ya d.ca).real_of_complex

theorem node_real_yt_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 3 1) 1=(nodeListDenominators[1]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyt (x 4) (x 3)).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 1 3 (fun u => (d.Gy d.ya u).re)
  · intro u; rw [node_value_physical]; rfl
  · exact (Gy_hasDerivAt_t d d.ya d.ca).real_of_complex

theorem node_real_tt_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 3 1) 2=(nodeListDenominators[2]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gtt (x 4) (x 3)).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 2 3 (fun u => (d.Gt d.ya u).re)
  · intro u; rw [node_value_physical]; rfl
  · exact (Gt_hasDerivAt_t d d.ya d.ca).real_of_complex

theorem node_complex_yy_re_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 7 1) 5=(nodeListDenominators[5]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyy ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 5 7 (fun u => (d.Gy ⟨u,d.yw.im⟩ d.w).re)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_re_hasDerivAt (Gy_hasDerivAt_y d d.yw d.w)

theorem node_complex_yy_im_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 7 1) 6=(nodeListDenominators[6]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyy ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).im := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 6 7 (fun u => (d.Gy ⟨u,d.yw.im⟩ d.w).im)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_im_hasDerivAt (Gy_hasDerivAt_y d d.yw d.w)

theorem node_complex_yt_re_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 5 1) 5=(nodeListDenominators[5]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyt ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 5 5 (fun u => (d.Gy d.yw ⟨u,d.w.im⟩).re)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_re_hasDerivAt (Gy_hasDerivAt_t d d.yw d.w)

theorem node_complex_yt_im_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 5 1) 6=(nodeListDenominators[6]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gyt ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).im := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 6 5 (fun u => (d.Gy d.yw ⟨u,d.w.im⟩).im)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_im_hasDerivAt (Gy_hasDerivAt_t d d.yw d.w)

theorem node_complex_tt_re_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 5 1) 7=(nodeListDenominators[7]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gtt ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).re := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 7 5 (fun u => (d.Gt d.yw ⟨u,d.w.im⟩).re)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_re_hasDerivAt (Gt_hasDerivAt_t d d.yw d.w)

theorem node_complex_tt_im_column (t : ℝ) (x : Fin 9 → ℝ) :
    nodeAlgebraicDerivative t x (Pi.single 5 1) 8=(nodeListDenominators[8]! : ℝ)*
      ((dataOfCoordinates (Fin.cons t x)).Gtt ⟨x 7,x 8⟩ ⟨x 5,x 6⟩).im := by
  let d := dataOfCoordinates (Fin.cons t x)
  apply node_update_derivative_eq t x 8 5 (fun u => (d.Gt d.yw ⟨u,d.w.im⟩).im)
  · intro u; rw [node_value_physical]; rfl
  · exact coordinate_im_hasDerivAt (Gt_hasDerivAt_t d d.yw d.w)

#print axioms node_real_yy_column
#print axioms node_complex_tt_im_column

end CatalanCore.Uniform.Root.G239.Curve.GeometryLocalProof
