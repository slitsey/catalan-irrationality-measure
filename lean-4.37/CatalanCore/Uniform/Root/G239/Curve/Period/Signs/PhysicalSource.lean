module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.RootProgram
public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Scale

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def scalarOperations (bases : Powers) (coordinate : ℂ) : Operations ℂ where
  constant := fun a den => GaussianInt.toComplex (⟨a.1,a.2⟩ : GaussianInt)/(den.value bases : ℂ)
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  coordinate := coordinate
  normalize := id

noncomputable def physicalNormalized (P : Parameters) : NormalizedData ℂ :=
  ⟨AlgebraicData.a1 P,AlgebraicData.a2 P,AlgebraicData.a3 P,AlgebraicData.b1 P,AlgebraicData.b2 P⟩

theorem scalar_shifted_horner (bases : Powers) (coordinate : ℂ) (cs : List ℂ)
    (hlen : cs.length = 5) (U h : ℂ) :
    let o := scalarOperations bases coordinate
    let sh := Program.shiftedQuartic o cs U
    sh.getD 0 (o.integer 0)+sh.getD 1 (o.integer 0)*h+
      sh.getD 2 (o.integer 0)*h^2+sh.getD 3 (o.integer 0)*h^3+
      sh.getD 4 (o.integer 0)*h^4 = Program.horner o (U+h) cs := by
  rcases cs with _ | ⟨c0,cs⟩
  · simp at hlen
  rcases cs with _ | ⟨c1,cs⟩
  · simp at hlen
  rcases cs with _ | ⟨c2,cs⟩
  · simp at hlen
  rcases cs with _ | ⟨c3,cs⟩
  · simp at hlen
  rcases cs with _ | ⟨c4,cs⟩
  · simp at hlen
  have hcs : cs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  subst cs
  norm_num [Program.shiftedQuartic,Program.horner,scalarOperations,
    Operations.integer,Operations.pow,Powers.value,GaussianInt.toComplex_def']
  ring

theorem source_horner_physical (bases : Powers) (ha : bases.a = 2)
    {P : Parameters} (d : AlgebraicData P) (coordinate z y : ℂ) :
    let o := scalarOperations bases coordinate
    Program.horner o y ((Program.sourceCoefficients o (physicalNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3)).map (fun row => Program.horner o z row)) = d.G y z := by
  norm_num [scalarOperations,physicalNormalized,Program.sourceCoefficients,
    Program.horner,Program.multiplyLists,Program.scaleList,Program.addLists,
    Operations.integer,Operations.pow,Powers.value,ha,GaussianInt.toComplex_def']
  simp only [AlgebraicData.G,AlgebraicData.GPolynomial,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A1,AlgebraicData.B1,AlgebraicData.C0,AlgebraicData.C2,
    AlgebraicData.A0,AlgebraicData.A3,AlgebraicData.B0,AlgebraicData.B4,AlgebraicData.beta]
  push_cast
  ring

/-- Bind the shifted polynomial without expanding the composed path in ring normalization. -/
theorem programRootQuantities_taylor (bases : Powers) (ha : bases.a = 2)
    {P : Parameters} (d : AlgebraicData P) (coordinate m l b U J h : ℂ) :
    let q := programRootQuantities (scalarOperations bases coordinate) (physicalNormalized P)
      (fun i => (d.v i : ℂ)) m l b U J
    q.residual+(1-q.inverseDefect)*h+q.quadratic*h^2+q.cubic*h^3+q.quartic*h^4 =
      J*d.G (U+h) (m+l*(2*coordinate)+b*(1-(2*coordinate)^2)) := by
  let o := scalarOperations bases coordinate
  let X := o.mul (o.integer 2) o.coordinate
  let z := o.add m (o.add (o.mul l X)
    (o.mul b (o.add (o.integer 1) (o.neg (o.pow X 2)))))
  let source := Program.sourceCoefficients o (physicalNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let cs := source.map (fun row => Program.horner o z row)
  let sh := Program.shiftedQuartic o cs U
  let zero := o.integer 0
  have hlen : cs.length = 5 := by
    simp only [cs,List.length_map,source,Program.sourceCoefficients,List.length_cons,List.length_nil]
  have ht := scalar_shifted_horner bases coordinate cs hlen U h
  have hone : o.integer 1 = 1 := by
    norm_num [o,scalarOperations,Operations.integer,Powers.value,GaussianInt.toComplex_def']
  change J*(sh.getD 0 zero)+(1-(o.integer 1+ -(J*(sh.getD 1 zero))))*h+
    J*(sh.getD 2 zero)*h^2+J*(sh.getD 3 zero)*h^3+J*(sh.getD 4 zero)*h^4 = _
  rw [hone]
  calc
    _ = J*(sh.getD 0 zero+sh.getD 1 zero*h+sh.getD 2 zero*h^2+
        sh.getD 3 zero*h^3+sh.getD 4 zero*h^4) := by ring
    _ = J*Program.horner o (U+h) cs := congrArg (fun v : ℂ => J*v) ht
    _ = J*d.G (U+h) z := congrArg (fun v : ℂ => J*v) (source_horner_physical bases ha d coordinate z (U+h))
    _ = _ := by
      congr 2
      dsimp [z,X,o]
      norm_num [scalarOperations,Operations.integer,Operations.pow,Powers.value,GaussianInt.toComplex_def']
      ring

#print axioms scalar_shifted_horner
#print axioms source_horner_physical
#print axioms programRootQuantities_taylor
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
