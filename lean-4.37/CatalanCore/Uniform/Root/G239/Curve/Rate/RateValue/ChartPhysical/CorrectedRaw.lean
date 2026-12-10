module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Substitution
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def rawCorrectedRow {A : Type*} (o : Operations A) (cs : List (List A)) (B R D : List A) (j : ℕ) : List A :=
  Program.multiplyLists o ((powers o B 4).getD j [])
    (addMany o ((List.range (5-j)).map (fun r =>
      Program.scaleList o (o.integer (Nat.choose (j+r) j))
        (Program.multiplyLists o (cs.getD (j+r) [])
          (Program.multiplyLists o ((powers o R 4).getD r []) ((powers o D 4).getD (4-(j+r)) []))))))

theorem scalar_rawCorrectedRow (bases : Powers) (x z : ℂ)
    (cs : List (List ℂ)) (B R D : List ℂ) (j : Fin 5) :
    (hornerPolynomial (rawCorrectedRow (scalarOperations bases x) cs B R D j)).eval z=
      (chartClearedQuartic (fun i : Fin 5 => (hornerPolynomial (cs.getD i [])).eval z)
        ((hornerPolynomial R).eval z) ((hornerPolynomial D).eval z) ((hornerPolynomial B).eval z)).getD j 0 := by
  unfold rawCorrectedRow
  rw [scalar_multiplyLists,scalar_powers bases x B 4 j (by omega),scalar_addMany]
  fin_cases j
  all_goals norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,List.map_map,Function.comp_apply,List.nil_append,List.append_nil]
  all_goals simp only [scalar_scaleList,scalar_multiplyLists,scalar_integer]
  all_goals simp only [scalar_powers bases x R 4 0 (by decide),
      scalar_powers bases x R 4 1 (by decide),
      scalar_powers bases x R 4 2 (by decide),
      scalar_powers bases x R 4 3 (by decide),
      scalar_powers bases x R 4 4 (by decide),
      scalar_powers bases x D 4 0 (by decide),
      scalar_powers bases x D 4 1 (by decide),
      scalar_powers bases x D 4 2 (by decide),
      scalar_powers bases x D 4 3 (by decide),
      scalar_powers bases x D 4 4 (by decide)]
  all_goals norm_num [Nat.choose,chartClearedQuartic,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C]
  all_goals first | (left; first | trivial | ring) | ring

#print axioms scalar_rawCorrectedRow
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source