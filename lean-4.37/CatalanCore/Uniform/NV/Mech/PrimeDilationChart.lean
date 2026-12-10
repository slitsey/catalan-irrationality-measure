module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial
open scoped BigOperators

/-- Every seed reduction is root-free at the selected prime. -/
def SeedReductionsRootFree {k : ℕ} (seeds : Fin k → ℤ[X]) (p : ℕ) : Prop :=
  ∀ i y, ((seeds i).map (Int.castRingHom (ZMod p))).eval y ≠ 0

/-- One integral residue chart for a rational value of the construction.
The p-adic integer model gives the same residue map as the local rational
ring. The residue identity is an identity of polynomials, with an independent
affine bijection for each seed. -/
structure PrimeDilationChart {k : ℕ} (seeds : Fin k → ℤ[X]) (p : ℕ) [Fact p.Prime]
    (value : ℚ) where
  polynomial : ℤ_[p][X]
  coordinate : ℤ_[p]
  multiplier : ℚ_[p]
  multiplier_ne_zero : multiplier ≠ 0
  evaluation : algebraMap ℚ ℚ_[p] value = multiplier * ((polynomial.eval coordinate : ℤ_[p]) : ℚ_[p])
  residueUnit : (ZMod p)ˣ
  slope : Fin k → (ZMod p)ˣ
  offset : Fin k → ZMod p
  exponent : Fin k → ℕ
  reduction : polynomial.map PadicInt.toZMod = C (residueUnit : ZMod p) *
    ∏ i : Fin k,
      (((seeds i).map (Int.castRingHom (ZMod p))).comp
        (C (slope i : ZMod p) * X + C (offset i))) ^ exponent i

/-- The chart identity and a nonzero normalization force a nonzero rational value. -/
theorem PrimeDilationChart.ne_zero {k p : ℕ} {seeds : Fin k → ℤ[X]} [Fact p.Prime]
    {value : ℚ} (chart : PrimeDilationChart seeds p value)
    (hroot : SeedReductionsRootFree seeds p) : value ≠ 0 := by
  classical
  have hlocal : chart.polynomial.eval chart.coordinate ≠ 0 := by
    intro hzero
    have h := congrArg (PadicInt.toZMod (p := p)) hzero
    rw [map_zero, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, chart.reduction,
      eval_mul, eval_C, eval_prod] at h
    refine (mul_ne_zero chart.residueUnit.ne_zero (Finset.prod_ne_zero_iff.mpr ?_)) h
    intro i hi
    rw [eval_pow, eval_comp]
    exact pow_ne_zero _ (hroot i _)
  intro hv
  have hvalue : algebraMap ℚ ℚ_[p] value = 0 := by rw [hv, map_zero]
  obtain hmul | hpoly := mul_eq_zero.mp (chart.evaluation.symm.trans hvalue)
  · exact chart.multiplier_ne_zero hmul
  · exact hlocal (PadicInt.coe_inj.mp (hpoly.trans PadicInt.coe_zero.symm))

#print axioms PrimeDilationChart.ne_zero

end CatalanCore.Uniform
