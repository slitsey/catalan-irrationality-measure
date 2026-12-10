module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartSource
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarLists

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem scalar_addMany (bases : Powers) (x : ℂ) (ps : List (List ℂ)) :
    hornerPolynomial (addMany (scalarOperations bases x) ps)=(ps.map hornerPolynomial).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simpa only [addMany,scalar_addLists,List.map_cons,List.sum_cons] using
      (congrArg (fun q => hornerPolynomial p+q) ih)

 theorem scalar_powersFrom (bases : Powers) (x : ℂ) (p current : List ℂ)
    (n i : ℕ) (hi : i≤n) :
    hornerPolynomial ((powersFrom (scalarOperations bases x) p n current).getD i [])=
      hornerPolynomial current*(hornerPolynomial p)^i := by
  induction n generalizing current i with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp [powersFrom]
  | succ n ih =>
    cases i with
    | zero => simp [powersFrom]
    | succ i =>
      simp only [powersFrom,List.getD_cons_succ]
      rw [ih _ i (by omega),scalar_multiplyLists,pow_succ]
      ring

 theorem scalar_powers (bases : Powers) (x : ℂ) (p : List ℂ) (n i : ℕ) (hi : i≤n) :
    hornerPolynomial ((powers (scalarOperations bases x) p n).getD i [])=
      (hornerPolynomial p)^i := by
  simpa [powers,hornerPolynomial,scalar_integer] using
    scalar_powersFrom bases x p [(scalarOperations bases x).integer 1] n i hi

 theorem scalar_scalarPowersFrom (bases : Powers) (x a c : ℂ) (n i : ℕ) (hi : i≤n) :
    (scalarPowersFrom (scalarOperations bases x) a n c).getD i 0=c*a^i := by
  induction n generalizing c i with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp [scalarPowersFrom]
  | succ n ih =>
    cases i with
    | zero => simp [scalarPowersFrom]
    | succ i =>
      simp only [scalarPowersFrom,List.getD_cons_succ]
      rw [ih _ i (by omega)]
      change (c*a)*a^i=c*a^(i+1)
      ring

 theorem scalar_scalarPowers (bases : Powers) (x a : ℂ) (n i : ℕ) (hi : i≤n) :
    (scalarPowers (scalarOperations bases x) a n).getD i 0=a^i := by
  simpa [scalarPowers,scalar_integer] using scalar_scalarPowersFrom bases x a 1 n i hi

 theorem hornerPolynomial_coeff (p : List ℂ) (i : ℕ) :
    (hornerPolynomial p).coeff i=p.getD i 0 := by
  induction p generalizing i with
  | nil => simp [hornerPolynomial]
  | cons a p ih =>
    cases i with
    | zero => simp [hornerPolynomial]
    | succ i => simpa [hornerPolynomial] using ih i

 theorem hornerPolynomial_take_add_drop (p : List ℂ) (n : ℕ) :
    hornerPolynomial p=hornerPolynomial (p.take n)+X^n*hornerPolynomial (p.drop n) := by
  induction n generalizing p with
  | zero => simp [hornerPolynomial]
  | succ n ih =>
    cases p with
    | nil => simp [hornerPolynomial]
    | cons a p =>
      simp only [List.take_succ_cons,List.drop_succ_cons,hornerPolynomial]
      rw [ih p]
      ring

#print axioms scalar_powers
#print axioms hornerPolynomial_take_add_drop
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
