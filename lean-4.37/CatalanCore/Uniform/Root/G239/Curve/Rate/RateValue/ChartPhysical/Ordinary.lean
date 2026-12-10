module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Substitution
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartOrdinary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem chart_five_entries {A : Type*} (cs : List A) (fallback : A) (hlen : cs.length=5) :
    cs=[cs.getD 0 fallback,cs.getD 1 fallback,cs.getD 2 fallback,cs.getD 3 fallback,cs.getD 4 fallback] := by
  have he : cs=List.ofFn (fun i : Fin 5 => cs.getD i fallback) := by
    apply List.ext_getElem (by simpa using hlen)
    intro i hi hi'
    simp only [List.getElem_ofFn]
    exact (List.getD_eq_getElem cs fallback hi).symm
  convert he using 1 <;> norm_num [List.ofFn_succ,List.ofFn_zero]

theorem scalar_ordinary_raw_evaluation (bases : Powers) (x z m V : ℂ)
    (hzi : z+Complex.I ≠ 0) (cs : List (List ℂ)) (hlen : cs.length=5) :
    Program.horner (scalarOperations bases x) V
      (List.ofFn (fun j : Fin 5 => (hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)).eval z))=
    (z+Complex.I)^8*Program.horner (scalarOperations bases x) (m/(z+Complex.I)+V/(z+Complex.I)^2)
      (cs.map (fun row => (hornerPolynomial row).eval z)) := by
  let c : Fin 5 → ℂ := fun i => (hornerPolynomial (cs.getD i [])).eval z
  have hrow (j : Fin 5) :
      (hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)).eval z=
        (chartClearedQuartic c (m*(z+Complex.I)) ((z+Complex.I)^2) 1).getD j 0 := by
    rw [scalar_rawOrdinaryRow bases x cs m j j.isLt]
    fin_cases j <;>
      norm_num [Nat.choose,List.range_succ,chartClearedQuartic,c,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X] <;> ring
  have hlist : List.ofFn (fun j : Fin 5 =>
      (hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)).eval z)=
      chartClearedQuartic c (m*(z+Complex.I)) ((z+Complex.I)^2) 1 := by
    simp_rw [hrow]
    apply List.ext_getElem (by simp [chartClearedQuartic])
    intro i hi hi'
    rw [List.getElem_ofFn,List.getD_eq_getElem _ 0 hi']
  rw [hlist,chart_cleared_quartic_eval bases x V _ _ 1 (pow_ne_zero 2 hzi)]
  have hm : cs.map (fun row => (hornerPolynomial row).eval z)=[c 0,c 1,c 2,c 3,c 4] := by
    have hh := chart_five_entries cs [] hlen
    rw [hh]
    norm_num [c]
  rw [hm]
  have he : (m*(z+Complex.I)+1*V)/(z+Complex.I)^2=m/(z+Complex.I)+V/(z+Complex.I)^2 := by
    field_simp [hzi] <;> ring
  rw [he]
  simp only [← pow_mul] <;> norm_num

#print axioms scalar_ordinary_raw_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source