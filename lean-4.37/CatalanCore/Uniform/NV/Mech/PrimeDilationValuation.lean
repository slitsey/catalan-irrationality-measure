module

public import CatalanCore.Uniform.NV.Mech.PrimeDilationChart
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

namespace CatalanCore.Uniform

open Polynomial

/-- Outside the integral coordinate chart, a unit leading coefficient gives
the separate unit chart after passing to the reciprocal coordinate. -/
theorem nonintegralPrimeDilationChart {p : ℕ} [Fact p.Prime] {value : ℚ}
    (P : ℤ_[p][X]) (y : ℚ_[p]) (hy : 1 < ‖y‖) (m : ℚ_[p]) (hm : m ≠ 0)
    (hLead : IsUnit P.leadingCoeff)
    (hEval : algebraMap ℚ ℚ_[p] value = m * P.eval₂ (algebraMap ℤ_[p] ℚ_[p]) y) :
    Nonempty (PrimeDilationChart (fun i : Fin 0 => i.elim0) p value) := by
  let φ := algebraMap ℤ_[p] ℚ_[p]
  have hy0 : y ≠ 0 := by
    intro hz
    simp [hz] at hy
    exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) hy
  have hinv : ‖y⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hy
  let z : ℤ_[p] := ⟨y⁻¹, hinv.le⟩
  have hz : PadicInt.toZMod z = 0 := by
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PadicInt.not_isUnit_iff]
    exact hinv
  let t := P.reverse.eval z
  have ht : PadicInt.toZMod t = PadicInt.toZMod P.leadingCoeff := by
    change PadicInt.toZMod (P.reverse.eval z) = _
    rw [← eval₂_at_apply, hz, eval₂_at_zero, coeff_zero_reverse]
  let u : (ZMod p)ˣ := hLead.unit.map PadicInt.toZMod.toMonoidHom
  have hu : (u : ZMod p) = PadicInt.toZMod t := by
    exact (congrArg PadicInt.toZMod hLead.unit_spec).trans ht.symm
  letI : Invertible y := invertibleOfNonzero hy0
  have hrev : φ t * y ^ P.natDegree = P.eval₂ φ y := by
    have hr := eval₂_reverse_mul_pow φ y P
    rw [invOf_eq_inv] at hr
    change P.reverse.eval₂ φ (φ z) * y ^ P.natDegree = _ at hr
    rwa [eval₂_at_apply] at hr
  refine ⟨{
    polynomial := C t
    coordinate := 0
    multiplier := m * y ^ P.natDegree
    multiplier_ne_zero := mul_ne_zero hm (pow_ne_zero _ hy0)
    evaluation := ?_
    residueUnit := u
    slope := fun i => i.elim0
    offset := fun i => i.elim0
    exponent := fun i => i.elim0
    reduction := ?_
  }⟩
  · rw [hEval, ← hrev, eval_C]
    change m * (φ t * y ^ P.natDegree) = m * y ^ P.natDegree * φ t
    ring
  · simp [hu]

#print axioms nonintegralPrimeDilationChart

end CatalanCore.Uniform
