module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PhysicalQuadratic
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodePath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanMeasure.Parametric

theorem scalar_quadratic_point (bases : Powers) (a b s : ℝ) (w : ℂ) :
    quadraticPoint (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) (a : ℂ) (b : ℂ) w=
      nodePath a b w s := by
  change w+((s-1/2 : ℝ) : ℂ)*((b : ℂ)-(a : ℂ)+((s-1/2 : ℝ) : ℂ)*
    ((scalarOperations bases ((s-1/2 : ℝ) : ℂ)).integer 2*((a : ℂ)+(b : ℂ))+
      (scalarOperations bases ((s-1/2 : ℝ) : ℂ)).integer (-4)*w))=nodePath a b w s
  simp only [scalar_integer]
  unfold nodePath
  push_cast
  ring

theorem scalar_quadratic_derivative (bases : Powers) (a b s : ℝ) (w : ℂ) :
    quadraticDerivative (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) (a : ℂ) (b : ℂ) w=
      nodePathDerivative a b w s := by
  change (b : ℂ)-(a : ℂ)+((scalarOperations bases ((s-1/2 : ℝ) : ℂ)).integer 2*
    ((s-1/2 : ℝ) : ℂ))*((scalarOperations bases ((s-1/2 : ℝ) : ℂ)).integer 2*((a : ℂ)+(b : ℂ))+
      (scalarOperations bases ((s-1/2 : ℝ) : ℂ)).integer (-4)*w)=nodePathDerivative a b w s
  simp only [scalar_integer]
  unfold nodePathDerivative
  push_cast
  ring

theorem physical_quadratic_path_identity {P : Parameters} (d : AlgebraicData P) (hnodes : d.Nodes)
    (bases : Powers) (ha : bases.a=2) (a b s : ℝ) (u : ℂ) :
    let o := scalarOperations bases ((s-1/2 : ℝ) : ℂ)
    let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    d.G (d.yw+((s-1/2 : ℝ) : ℂ)*u) (nodePath a b d.w s)=
      ((s-1/2 : ℝ) : ℂ)^2*Program.horner o u (quadraticTransformed o cs a b d.w d.yw) := by
  have ht := scalar_quadratic_point bases a b s d.w
  change d.w+((s-1/2 : ℝ) : ℂ)*quadraticFactor
    (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) a b d.w=nodePath a b d.w s at ht
  have hp := physical_quadratic_identity d hnodes bases ha (a : ℂ) (b : ℂ) ((s-1/2 : ℝ) : ℂ) u
  dsimp only at hp
  rw [ht] at hp
  exact hp

theorem physical_quadratic_regular_identity {P : Parameters} (d : AlgebraicData P)
    (bases : Powers) (ha : bases.a=2) (a b s : ℝ) (y : ℂ) :
    let o := scalarOperations bases ((s-1/2 : ℝ) : ℂ)
    let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    Program.horner o y (quadraticRegular o cs a b d.w)=d.G y (nodePath a b d.w s) := by
  have hp := scalar_source_G d bases ha ((s-1/2 : ℝ) : ℂ) (nodePath a b d.w s) y
  change Program.horner (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) y
    ((Program.sourceCoefficients (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) (algebraicNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3)).map (Program.horner (scalarOperations bases ((s-1/2 : ℝ) : ℂ))
        (quadraticPoint (scalarOperations bases ((s-1/2 : ℝ) : ℂ)) a b d.w)))=d.G y (nodePath a b d.w s)
  rw [scalar_quadratic_point]
  exact hp

#print axioms physical_quadratic_path_identity
#print axioms physical_quadratic_regular_identity
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
