module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarLists

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem powersFrom_length {A : Type*} (o : Operations A) (p current : List A) (n : ℕ) :
    (powersFrom o p n current).length=n+1 := by
  induction n generalizing current with
  | zero => rfl
  | succ n ih => simp [powersFrom,ih]

 theorem powers_length {A : Type*} (o : Operations A) (p : List A) (n : ℕ) :
    (powers o p n).length=n+1 := powersFrom_length o p _ n

 theorem scalar_powers_default (bases : Powers) (x : ℂ) (p fallback : List ℂ)
    (n i : ℕ) (hi : i≤n) :
    hornerPolynomial ((powers (scalarOperations bases x) p n).getD i fallback)=
      (hornerPolynomial p)^i := by
  have hh : i<(powers (scalarOperations bases x) p n).length := by rw [powers_length]; omega
  rw [List.getD_eq_getElem _ fallback hh,← List.getD_eq_getElem _ [] hh]
  exact scalar_powers bases x p n i hi

 theorem getD_take (p : List ℂ) (n i : ℕ) :
    (p.take n).getD i 0=if i<n then p.getD i 0 else 0 := by
  induction n generalizing p i with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp
    | cons a p =>
      cases i with
      | zero => simp
      | succ i => simpa using ih p i

 theorem hornerPolynomial_take_eq (p : List ℂ) (n : ℕ)
    (h : ∀ (i : ℕ), (n ≤ i) → ((hornerPolynomial p).coeff i = 0)) :
    hornerPolynomial (p.take n)=hornerPolynomial p := by
  ext i
  rw [hornerPolynomial_coeff,getD_take,hornerPolynomial_coeff]
  split_ifs with hi
  · rfl
  · simpa only [hornerPolynomial_coeff] using (h i (by omega)).symm

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
