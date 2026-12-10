module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Ordinary
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedEvaluation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarSource
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_ordinary_evaluation_of_truncation (bases : Powers) (x z m V : ℂ)
    (hzi : z+Complex.I ≠ 0) (cs : List (List ℂ)) (hlen : cs.length=5) (degree : ℕ)
    (ht : ∀ j : Fin 5,
      hornerPolynomial ((ordinary (scalarOperations bases x) cs m degree).getD j [])=
        hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)) :
    Program.horner (scalarOperations bases x) V
      ((ordinary (scalarOperations bases x) cs m degree).map (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*Program.horner (scalarOperations bases x) (m/(z+Complex.I)+V/(z+Complex.I)^2)
        (cs.map (fun row => (hornerPolynomial row).eval z)) := by
  have hl : (ordinary (scalarOperations bases x) cs m degree).length=5 := by
    simp only [ordinary,List.length_map,List.length_range]
  rw [← chart_eval_values_ofFn _ z 5 hl]
  have he : List.ofFn (fun j : Fin 5 =>
      (hornerPolynomial ((ordinary (scalarOperations bases x) cs m degree).getD j [])).eval z)=
      List.ofFn (fun j : Fin 5 => (hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)).eval z) := by
    apply congrArg List.ofFn
    funext j
    exact congrArg (fun q : ℂ[X] => q.eval z) (ht j)
  rw [he]
  exact scalar_ordinary_raw_evaluation bases x z m V hzi cs hlen

theorem scalar_ordinary_physical_evaluation {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x z m V : ℂ) (hzi : z+Complex.I ≠ 0) (degree : ℕ)
    (ht : ∀ j : Fin 5,
      hornerPolynomial ((ordinary (scalarOperations bases x)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m degree).getD j [])=
        hornerPolynomial (rawOrdinaryRow (scalarOperations bases x)
          (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
            (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m j)) :
    Program.horner (scalarOperations bases x) V
      ((ordinary (scalarOperations bases x)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m degree).map (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*d.G (m/(z+Complex.I)+V/(z+Complex.I)^2) z := by
  have he := scalar_ordinary_evaluation_of_truncation bases x z m V hzi
    (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3))
    (by simp only [Program.sourceCoefficients,List.length_map,List.length_cons,List.length_nil]) degree ht
  have hm : (fun row => (hornerPolynomial row).eval z)=Program.horner (scalarOperations bases x) z :=
    funext (fun row => (scalar_horner bases x z row).symm)
  rw [hm,scalar_source_G d bases ha] at he
  simpa only [hm] using he

#print axioms scalar_ordinary_physical_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source