module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.Correction
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarShift

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

 theorem pathRoot_preconditioned_identity (t : NodeParameter) (input : RootInput) (s : ℝ) (y : ℂ)
    (hroot : Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) y
      (pathRootCoefficients input (familyData t) s)=0) :
    let U := inputFunction input.approximation s
    let J := inputFunction input.inverse s
    let q := pathRootTaylor input (familyData t) s
    J*q 0+(1-(1-J*q 1))*(y-U)+(J*q 2)*(y-U)^2+(J*q 3)*(y-U)^3+(J*q 4)*(y-U)^4=0 := by
  let U := inputFunction input.approximation s
  let J := inputFunction input.inverse s
  let q := pathRootTaylor input (familyData t) s
  have hlen : (pathRootCoefficients input (familyData t) s).length=5 := by
    cases h : input.transformed <;> simp [pathRootCoefficients,h,Program.transformedCoefficients,Program.regularCoefficients,Program.sourceCoefficients]
  have he := scalar_shifted_horner unitBases ((s-1/2:ℝ):ℂ) U (y-U)
    (pathRootCoefficients input (familyData t) s) hlen
  dsimp only at he
  rw [add_sub_cancel,hroot] at he
  change (0:ℂ)=q 0+q 1*(y-U)+q 2*(y-U)^2+q 3*(y-U)^3+q 4*(y-U)^4 at he
  dsimp only
  linear_combination -J*he

#print axioms pathRoot_preconditioned_identity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

