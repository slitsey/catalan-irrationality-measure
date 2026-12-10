module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Evaluation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_corrected_inputs (bases : Powers) (x z : ℂ) (d : NormalizedData ℂ) :
    let o := scalarOperations bases x
    let zc := [o.integer 0,o.integer 1]
    let zm := [o.integer (-1),o.integer 1]
    let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
    let B := Program.multiplyLists o zc zm
    let D := Program.multiplyLists o B (Program.multiplyLists o zi zi)
    let R := Program.multiplyLists o zi (addMany o [
      Program.scaleList o (o.neg d.b1) (Program.multiplyLists o zm zi),
      Program.scaleList o (o.neg d.b2) (Program.multiplyLists o zc zi),
      Program.scaleList o (o.integer (-1)) B])
    (hornerPolynomial B).eval z=z*(z-1) ∧
      (hornerPolynomial D).eval z=z*(z-1)*(z+Complex.I)^2 ∧
      (hornerPolynomial R).eval z=(z+Complex.I)*(-d.b1*(z-1)*(z+Complex.I)-d.b2*z*(z+Complex.I)-z*(z-1)) := by
  dsimp only
  simp only [scalar_multiplyLists,scalar_addMany,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    scalar_scaleList,scalar_integer]
  simp only [scalarOperations,hornerPolynomial,eval_add,eval_mul,eval_C,eval_X,eval_zero]
  have hI : (scalarOperations bases x).constant (0,1) ⟨0,0,0,0⟩=Complex.I := by
    simp [scalarOperations,Powers.value,GaussianInt.toComplex_def']
  simp only [scalarOperations] at hI
  rw [hI]
  constructor
  · ring
  constructor <;> ring

theorem corrected_reference_substitution (z b1 b2 V : ℂ) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hi : z+Complex.I ≠ 0) :
    ((z+Complex.I)*(-b1*(z-1)*(z+Complex.I)-b2*z*(z+Complex.I)-z*(z-1))+z*(z-1)*V)/
      (z*(z-1)*(z+Complex.I)^2)=
      -b1/z-b2/(z-1)-1/(z+Complex.I)+V/(z+Complex.I)^2 := by
  field_simp [hz,hm,hi] <;> ring

#print axioms scalar_corrected_inputs
#print axioms corrected_reference_substitution
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source