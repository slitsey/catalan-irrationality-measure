module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedRaw
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Weighted
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem chart_eval_values_ofFn (cs : List (List ℂ)) (z : ℂ) (n : ℕ) (hlen : cs.length=n) :
    List.ofFn (fun i : Fin n => (hornerPolynomial (cs.getD i [])).eval z)=
      cs.map (fun row => (hornerPolynomial row).eval z) := by
  apply List.ext_getElem (by simp only [List.length_ofFn,List.length_map,hlen])
  intro i hi hi'
  have hic : i<cs.length := by simpa only [List.length_map] using hi'
  rw [List.getElem_ofFn,List.getElem_map,List.getD_eq_getElem cs [] hic]

theorem scalar_corrected_evaluation_of_factors (bases : Powers) (x z V : ℂ)
    (cs qs : List (List ℂ)) (hcs : cs.length=5) (hqs : qs.length=5) (B R D : List ℂ)
    (hB : (hornerPolynomial B).eval z ≠ 0) (hD : (hornerPolynomial D).eval z ≠ 0)
    (hf : ∀ j : Fin 5,
      (hornerPolynomial (rawCorrectedRow (scalarOperations bases x) cs B R D j)).eval z=
        ((hornerPolynomial B).eval z)^4*(hornerPolynomial (qs.getD j [])).eval z) :
    Program.horner (scalarOperations bases x) V (qs.map (fun row => (hornerPolynomial row).eval z))=
      (((hornerPolynomial D).eval z)/((hornerPolynomial B).eval z))^4*
        Program.horner (scalarOperations bases x)
          (((hornerPolynomial R).eval z+(hornerPolynomial B).eval z*V)/(hornerPolynomial D).eval z)
          (cs.map (fun row => (hornerPolynomial row).eval z)) := by
  let c : Fin 5 → ℂ := fun j => (hornerPolynomial (cs.getD j [])).eval z
  let q : Fin 5 → ℂ := fun j => (hornerPolynomial (qs.getD j [])).eval z
  let bv := (hornerPolynomial B).eval z
  let rv := (hornerPolynomial R).eval z
  let dv := (hornerPolynomial D).eval z
  have hh (j : Fin 5) : bv^4*q j=(chartClearedQuartic c rv dv bv).getD j 0 :=
    (hf j).symm.trans (scalar_rawCorrectedRow bases x z cs B R D j)
  have he : List.ofFn (fun j : Fin 5 => bv^4*q j)=chartClearedQuartic c rv dv bv := by
    apply List.ext_getElem (by simp [chartClearedQuartic])
    intro i hi hi'
    have hi5 : i<5 := by simpa only [List.length_ofFn] using hi
    rw [List.getElem_ofFn,← List.getD_eq_getElem _ 0 hi']
    exact hh ⟨i,hi5⟩
  have hmap : (qs.map (fun row => (hornerPolynomial row).eval z)).map (fun a => bv^4*a)=
      chartClearedQuartic c rv dv bv := by
    rw [← chart_eval_values_ofFn qs z 5 hqs]
    simpa only [List.map_ofFn,Function.comp_def] using he
  have hh := chart_horner_map_mul bases x V (bv^4) (qs.map (fun row => (hornerPolynomial row).eval z))
  rw [hmap,chart_cleared_quartic_eval bases x V rv dv bv hD] at hh
  have hc : cs.map (fun row => (hornerPolynomial row).eval z)=[c 0,c 1,c 2,c 3,c 4] := by
    rw [← chart_eval_values_ofFn cs z 5 hcs]
    norm_num [c,List.ofFn_succ,List.ofFn_zero]
  rw [hc]
  change Program.horner (scalarOperations bases x) V (qs.map (fun row => (hornerPolynomial row).eval z))=
    (dv/bv)^4*Program.horner (scalarOperations bases x) ((rv+bv*V)/dv) [c 0,c 1,c 2,c 3,c 4]
  have hscale : bv^4*(dv/bv)^4=dv^4 := by
    rw [div_pow]
    field_simp [show bv ≠ 0 from hB]
  apply mul_left_cancel₀ (pow_ne_zero 4 (show bv ≠ 0 from hB))
  calc
    bv^4*Program.horner (scalarOperations bases x) V (qs.map (fun row => (hornerPolynomial row).eval z))=
        dv^4*Program.horner (scalarOperations bases x) ((rv+bv*V)/dv) [c 0,c 1,c 2,c 3,c 4] := hh.symm
    _=bv^4*((dv/bv)^4*Program.horner (scalarOperations bases x) ((rv+bv*V)/dv) [c 0,c 1,c 2,c 3,c 4]) := by
      rw [← mul_assoc,hscale]

#print axioms scalar_corrected_evaluation_of_factors
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source