module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PhysicalTransformed
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Root.G239.Curve
open CatalanMeasure.Parametric

theorem scalar_cubicFactor_path (bases : Powers) (ha : bases.a=2) (hb : bases.b=5) (w : ℂ) (s : ℝ) :
    Program.cubicFactor (scalarOperations bases ((s-1/2:ℝ):ℂ)) w=Loop.cubicFactor w s := by
  norm_num [Program.cubicFactor,scalarOperations,Operations.integer,Operations.pow,Powers.value,
    ha,hb,GaussianInt.toComplex_def',Loop.cubicFactor]
  push_cast
  ring

theorem scalar_cubic_path (bases : Powers) (ha : bases.a=2) (hb : bases.b=5) (w : ℂ) (s : ℝ) :
    w+((s-1/2:ℝ):ℂ)*Program.cubicFactor (scalarOperations bases ((s-1/2:ℝ):ℂ)) w=cubicPath w s := by
  rw [scalar_cubicFactor_path bases ha hb]
  have hh := cubicPath_factor w s
  linear_combination -hh

theorem physical_regular_path {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (hb : bases.b=5) (s : ℝ) (y : ℂ) :
    let o := scalarOperations bases ((s-1/2:ℝ):ℂ)
    let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    Program.horner o y (Program.regularCoefficients o cs d.w)=d.G y (cubicPath d.w s) := by
  let o := scalarOperations bases ((s-1/2:ℝ):ℂ)
  have ht : o.normalize (o.add d.w (o.mul o.coordinate (Program.cubicFactor o d.w)))=cubicPath d.w s :=
    scalar_cubic_path bases ha hb d.w s
  change Program.horner o y (Program.regularCoefficients o _ d.w)=_
  rw [Program.regularCoefficients,ht]
  simpa only [show o.normalize=id from rfl,id_eq] using scalar_source_G d bases ha ((s-1/2:ℝ):ℂ) (cubicPath d.w s) y

namespace G239
open CatalanCore.GNV

theorem pathRoot_physical_identity (input : RootInput) (d : AlgebraicData g239) (hnodes : d.Nodes) (s : ℝ) (y : ℂ) :
    d.G (if input.transformed then d.yw+((s-1/2:ℝ):ℂ)*y else y) (cubicPath d.w s)=
      (if input.transformed then ((s-1/2:ℝ):ℂ)^2 else 1)*
        Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) y (pathRootCoefficients input d s) := by
  cases ht : input.transformed with
  | false =>
    simp only [ht,Bool.false_eq_true,↓reduceIte,one_mul,pathRootCoefficients]
    exact (physical_regular_path d unitBases rfl rfl s y).symm
  | true =>
    have hh := physical_transformed_identity d hnodes unitBases rfl ((s-1/2:ℝ):ℂ) y
    dsimp only at hh
    rw [scalar_cubic_path unitBases rfl rfl] at hh
    simpa only [ht,↓reduceIte,pathRootCoefficients] using hh

end G239
#print axioms G239.pathRoot_physical_identity
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
