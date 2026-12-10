module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedEvaluation
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedInputs
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.ActualSource
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_corrected_physical_evaluation {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x z V : ℂ) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hi : z+Complex.I ≠ 0) :
    let o := scalarOperations bases x
    let nd := algebraicNormalized P
    let cs := Program.sourceCoefficients o nd (d.v 0) (d.v 1) (d.v 2) (d.v 3)
    let zc := [o.integer 0,o.integer 1]
    let zm := [o.integer (-1),o.integer 1]
    let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
    let B := Program.multiplyLists o zc zm
    let D := Program.multiplyLists o B (Program.multiplyLists o zi zi)
    let R := Program.multiplyLists o zi (addMany o [
      Program.scaleList o (o.neg nd.b1) (Program.multiplyLists o zm zi),
      Program.scaleList o (o.neg nd.b2) (Program.multiplyLists o zc zi),
      Program.scaleList o (o.integer (-1)) B])
    let qs := corrected o nd cs
    (∀ j : Fin 5, (hornerPolynomial (rawCorrectedRow o cs B R D j)).eval z=
      ((hornerPolynomial B).eval z)^4*(hornerPolynomial (qs.getD j [])).eval z) →
      Program.horner o V (qs.map (fun row => (hornerPolynomial row).eval z))=
        (z+Complex.I)^8*d.G
          (-(AlgebraicData.b1 P : ℂ)/z-(AlgebraicData.b2 P : ℂ)/(z-1)-1/(z+Complex.I)+V/(z+Complex.I)^2) z := by
  dsimp only
  intro hf
  let o := scalarOperations bases x
  let nd := algebraicNormalized P
  let cs := Program.sourceCoefficients o nd (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let zc := [o.integer 0,o.integer 1]
  let zm := [o.integer (-1),o.integer 1]
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let B := Program.multiplyLists o zc zm
  let D := Program.multiplyLists o B (Program.multiplyLists o zi zi)
  let R := Program.multiplyLists o zi (addMany o [
    Program.scaleList o (o.neg nd.b1) (Program.multiplyLists o zm zi),
    Program.scaleList o (o.neg nd.b2) (Program.multiplyLists o zc zi),
    Program.scaleList o (o.integer (-1)) B])
  let qs := corrected o nd cs
  have hc := scalar_corrected_inputs bases x z nd
  change (hornerPolynomial B).eval z=z*(z-1) ∧
    (hornerPolynomial D).eval z=z*(z-1)*(z+Complex.I)^2 ∧
    (hornerPolynomial R).eval z=(z+Complex.I)*(-(AlgebraicData.b1 P : ℂ)*(z-1)*(z+Complex.I)-
      (AlgebraicData.b2 P : ℂ)*z*(z+Complex.I)-z*(z-1)) at hc
  obtain ⟨hB,hD,hR⟩ := hc
  have hBn : (hornerPolynomial B).eval z ≠ 0 := by rw [hB]; exact mul_ne_zero hz hm
  have hDn : (hornerPolynomial D).eval z ≠ 0 := by
    rw [hD]; exact mul_ne_zero (mul_ne_zero hz hm) (pow_ne_zero 2 hi)
  have he := scalar_corrected_evaluation_of_factors bases x z V cs qs
    (chart_source_length o nd _ _ _ _)
    (by simp only [qs,corrected,List.length_map,List.length_range]) B R D hBn hDn hf
  have hmap : (fun row => (hornerPolynomial row).eval z)=Program.horner (scalarOperations bases x) z :=
    funext (fun row => (scalar_horner bases x z row).symm)
  change Program.horner o V (qs.map (fun row => (hornerPolynomial row).eval z))=_
  dsimp only [cs] at he
  rw [hmap,scalar_source_G d bases ha,hB,hD,hR,
    corrected_reference_substitution z (AlgebraicData.b1 P) (AlgebraicData.b2 P) V hz hm hi] at he
  have hratio : (z*(z-1)*(z+Complex.I)^2)/(z*(z-1))=(z+Complex.I)^2 := by
    exact mul_div_cancel_left₀ _ (mul_ne_zero hz hm)
  rw [hratio,← pow_mul] at he
  norm_num only [Nat.reduceMul] at he
  simpa only [hmap] using he

#print axioms scalar_corrected_physical_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source