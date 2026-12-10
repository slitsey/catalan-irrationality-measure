module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Weighted
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Rows
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_chart_evaluation (bases : Powers) (ha : bases.a=2)
    (s anchor height u : ℂ) (hs : s ≠ 0) (power : ℕ) (d : NormalizedData ℂ) (v : List ℂ) (k : Fin 4) :
    let o := scalarOperations bases (s-1/2)
    let cs := Program.sourceCoefficients o d (v.getD 0 0) (v.getD 1 0) (v.getD 2 0) (v.getD 3 0)
    let Z := anchor*s^power+Complex.I*height*(1-s)^power
    Program.horner o u (chartCoefficients o d v k anchor height power)=
      (s^power)^chartDegree k*Program.horner o ((Z+Complex.I*s^power)^2*u)
        ((chartRows o d cs k).map (fun row => (hornerPolynomial row).eval (Z/s^power))) := by
  dsimp only
  let o := scalarOperations bases (s-1/2)
  let cs := Program.sourceCoefficients o d (v.getD 0 0) (v.getD 1 0) (v.getD 2 0) (v.getD 3 0)
  let rows := chartRows o d cs k
  let Z := anchor*s^power+Complex.I*height*(1-s)^power
  have hhalf : o.constant (1,0) ⟨1,0,0,0⟩=(1/2 : ℂ) := by
    simp [o,scalarOperations,Powers.value,GaussianInt.toComplex_def',ha]
  have hI : o.constant (0,1) ⟨0,0,0,0⟩=Complex.I := by
    simp [o,scalarOperations,Powers.value,GaussianInt.toComplex_def']
  have hcoord : o.add o.coordinate (o.constant (1,0) ⟨1,0,0,0⟩)=s := by
    change (s-1/2)+_=s
    rw [hhalf]
    ring
  have h := scalar_weighted_homogeneous_evaluation bases (s-1/2) Z (s^power) (Z+Complex.I*s^power) u
    (pow_ne_zero _ hs) (chartDegree k) rows
    (fun row hr => chartRows_row_length o d cs k row hr) (by rw [chartRows_length])
  change Program.horner o u (chartCoefficients o d v k anchor height power)=_
  have he : chartCoefficients o d v k anchor height power=
      (homogeneous o Z (s^power) (chartDegree k) rows).zipIdx.map
        (fun ci => ci.1*(scalarPowers o (Z+Complex.I*s^power) 8).getD (2*ci.2) 0) := by
    simp only [chartCoefficients,hcoord,show o=scalarOperations bases (s-1/2) from rfl,scalar_pow,scalar_integer]
    simp [rows,chartRows,chartMark,chartDegree,cs,Z,o,scalarOperations,Operations.integer,
      Powers.value,GaussianInt.toComplex_def',ha,sub_eq_add_neg]

  rw [he]
  exact h

#print axioms scalar_chart_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source