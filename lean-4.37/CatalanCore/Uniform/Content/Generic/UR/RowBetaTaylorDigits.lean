module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Finset Polynomial

theorem betaTaylorCoeff {k : Type*} [CommRing k] (F : k[X]) (c : k) (m B : ℕ)
    (hB : F.natDegree < B) :
    (taylor c F).coeff m = ∑ t : Fin B, (t.val.choose m : k) * F.coeff t * c^(t.val-m) := by
  calc
    _ = ∑ t ∈ range B, (t.choose m : k) * F.coeff t * c^(t-m) := by
      rw [taylor_coeff]
      conv_lhs => rw [F.as_sum_range' B hB]
      simp [map_sum, hasseDeriv_monomial, smul_eq_mul, Polynomial.eval_finsetSum]
    _ = _ := (Fin.sum_univ_eq_sum_range
      (fun t => (t.choose m : k) * F.coeff t * c^(t-m)) B).symm

theorem betaChoose_digit {p : ℕ} [hp : Fact p.Prime] (u i s t : ℕ) (hs : s < p) (ht : t < p) :
    (((p*u+s).choose (p*i+t)) : ZMod p) = (u.choose i : ZMod p) * (s.choose t : ZMod p) := by
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*u+s) (k := p*i+t)
  have hc := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hm
  rw [Nat.cast_mul] at hc
  have du : (p*u+s) / p = u := by
    rw [Nat.add_comm (p*u) s, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hs, zero_add]
  have di : (p*i+t) / p = i := by
    rw [Nat.add_comm (p*i) t, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt ht, zero_add]
  simpa [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht, du, di, mul_comm] using hc

theorem betaDigitTaylor_plus {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X])
    (B i : ℕ) (j : Fin p) (hB : F.natDegree < B*p) :
    (taylor 1 F).coeff (p*i+j) =
      ∑ s : Fin p, (s.val.choose j : ZMod p) * ∑ u : Fin B, (u.val.choose i : ZMod p) * F.coeff (p*u+s) := by
  rw [betaTaylorCoeff F 1 _ _ hB]
  let e : Fin B × Fin p ≃ Fin (B*p) := finProdFinEquiv
  have he (f : Fin (B*p) → ZMod p) : ∑ x, f x = ∑ x : Fin B × Fin p, f (e x) :=
    (Equiv.sum_comp e f).symm
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  have hidx : (e (u,s)).val = p*u.val+s := by simp [e, finProdFinEquiv, Nat.add_comm]
  rw [hidx, betaChoose_digit _ _ _ _ s.isLt j.isLt, one_pow, mul_one]
  ring

end CatalanCore.Uniform.Content.Generic.UR
