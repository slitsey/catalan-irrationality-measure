module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.AffinePolynomial
public import CatalanCore.Uniform.Root.G239.Curve.ListPolynomialSound
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial

noncomputable def value : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, x => (a : ℝ)+x*value p x

theorem value_add (p q : Poly) (x : ℝ) : value (add p q) x=value p x+value q x := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q => simp only [add,value,Int.cast_add,ih]; ring

theorem value_scale (a : ℤ) (p : Poly) (x : ℝ) : value (scale a p) x=(a : ℝ)*value p x := by
  by_cases ha : a=0
  · simp [ha,scale,value]
  · induction p with
    | nil => simp [scale,value]
    | cons b p ih => simp only [scale,ha,↓reduceIte,List.map_cons,value,Int.cast_mul] at *; rw [ih]; ring

theorem value_mul (p q : Poly) (x : ℝ) : value (mul p q) x=value p x*value q x := by
  induction p with
  | nil => simp [mul,value]
  | cons a p ih => simp only [mul,value_add,value_scale,value,Int.cast_zero,zero_add,ih]; ring

theorem abs_value_le_mass (p : Poly) {x : ℝ} (hx : |x|≤1) :
    |value p x|≤(mass p : ℝ) := by
  induction p with
  | nil => simp [value,mass]
  | cons a p ih =>
    simp only [value,mass,Nat.cast_add]
    calc
      |(a : ℝ)+x*value p x| ≤ |(a : ℝ)|+|x| *|value p x| := by simpa [abs_mul] using abs_add_le (a : ℝ) (x*value p x)
      _ ≤ |(a : ℝ)|+1*(mass p : ℝ) := add_le_add le_rfl (mul_le_mul hx ih (abs_nonneg _) (by norm_num))
      _ = (a.natAbs : ℝ)+(mass p : ℝ) := by simp

theorem value_powers (p v : Poly) (n k : ℕ) (x : ℝ) (hk : k<n) :
    value (powers p n v)[k]! x=(value p x)^k*value v x := by
  induction n generalizing k v with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => simp [powers]
    | succ k =>
      rw [powers,List.getElem!_cons_succ,ih (mul p v) k (by omega),value_mul,pow_succ]
      ring

theorem value_linearCombination (as : List ℤ) (ps : List Poly) (x : ℝ) :
    value (linearCombination as ps) x =
      ListPolynomial.linearValue as (ps.map (fun p => value p x)) := by
  induction as generalizing ps with
  | nil => simp [linearCombination,value,ListPolynomial.linearValue]
  | cons a as ih =>
    cases ps with
    | nil => simp [linearCombination,value,ListPolynomial.linearValue]
    | cons p ps => simp [linearCombination,value_add,value_scale,ih,ListPolynomial.linearValue]

#print axioms abs_value_le_mass
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.AffinePolynomial
