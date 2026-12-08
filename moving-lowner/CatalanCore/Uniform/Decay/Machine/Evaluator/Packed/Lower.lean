module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Readout

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

open Polynomial

private theorem mass_sub_constant (p : Polynomial GaussianInt) :
    polynomialMass (p-C (p.coeff 0)) + gaussianMass (p.coeff 0) = polynomialMass p := by
  let q := p-C (p.coeff 0)
  have hq : q.natDegree < p.natDegree+1 := by
    have h := Polynomial.natDegree_sub_le p (C (p.coeff 0))
    simp only [Polynomial.natDegree_C, max_eq_left (Nat.zero_le _)] at h
    exact Nat.lt_succ_of_le h
  rw [polynomialMass_range q (p.natDegree+1) hq,
    polynomialMass_range p (p.natDegree+1) (by omega)]
  have hp (i : ℕ) : gaussianMass (q.coeff i) +
      (if i=0 then gaussianMass (p.coeff 0) else 0) = gaussianMass (p.coeff i) := by
    by_cases hi : i=0
    · subst i
      simp [q, gaussianMass]
    · simp [q, Polynomial.coeff_C, hi]
  have hsum := Finset.sum_congr (s₁ := Finset.range (p.natDegree+1)) rfl (fun i _ => hp i)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    Nat.zero_lt_succ, if_true] using hsum

/-- Constant coefficient minus the exact l1 norm of the remaining coefficients. -/
theorem gaussian_eval_lower (p : Polynomial GaussianInt) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((max (p.coeff 0).re.natAbs (p.coeff 0).im.natAbs : ℕ) : ℝ) -
      ((polynomialMass p-gaussianMass (p.coeff 0) : ℕ) : ℝ) ≤
        ‖p.eval₂ GaussianInt.toComplex z‖ := by
  let q := p-C (p.coeff 0)
  have hm := mass_sub_constant p
  change polynomialMass q + gaussianMass (p.coeff 0) = polynomialMass p at hm
  have he : polynomialMass q = polynomialMass p-gaussianMass (p.coeff 0) := by omega
  have htail := gaussian_eval_mass_range q (q.natDegree+1) (by omega) z hz
  rw [← polynomialMass_range q _ (by omega), he] at htail
  simp only [q, Polynomial.eval₂_sub, Polynomial.eval₂_C] at htail
  have hl := gaussian_constant_lower (p.coeff 0)
  have hr := norm_sub_norm_le (GaussianInt.toComplex (p.coeff 0)) (p.eval₂ GaussianInt.toComplex z)
  rw [norm_sub_rev] at hr
  linarith

/-- An integer lower bound before dividing by the exact polynomial scale. -/
def circuitLower (e : Circuit) : ℤ :=
  let c := e.evaluate (RingHom.id _) 0
  ((max c.re.natAbs c.im.natAbs : ℕ) : ℤ) - ((circuitMass e-gaussianMass c : ℕ) : ℤ)

 theorem circuitLower_bound (e : Circuit) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (circuitLower e : ℝ) ≤ ‖e.evaluate GaussianInt.toComplex z‖ := by
  have h0 : e.evaluate (RingHom.id _) 0 = e.polynomial.coeff 0 := by
    exact (e.eval_exact (0 : GaussianInt)).trans (Polynomial.coeff_zero_eq_eval_zero e.polynomial).symm
  simp only [circuitLower, h0, circuitMass_exact, Int.cast_sub, Int.cast_natCast,
    Circuit.complex_exact]
  exact gaussian_eval_lower e.polynomial z hz

end CatalanCore.Uniform.Decay.Machine.Fast.Packing



