module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.PairingIntegrability

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Complex

theorem pairingIntegrand_rowMass (p : Tuple) (hC : 2 ≤ p.C.toNat) (t k : ℂ)
    (e : ℤ) (B Q : ℕ) (z s : ℝ) :
    pairingIntegrand (rowMass p t k e) tau B Q z s =
      weight t k z * (rowDensity e (p.C.toNat + 1) p.h.toNat z : ℂ) *
        (betaKernel B Q (tt z) s : ℂ) := by
  have heq := congrArg Complex.ofReal (rowDensity_kernel e hC p.h.toNat z s)
  unfold pairingIntegrand rowMass betaKernel
  push_cast at heq ⊢
  linear_combination (weight t k z * ((s : ℂ) ^ B * (1 - (s : ℂ)) ^ (Q + 1))) * heq

theorem integral_pairingIntegrand_rowMass {p : Tuple} (hp : p.Adm) (t k : ℂ)
    (e : ℤ) (c : ℕ) (z : ℝ) :
    (∫ s in Icc (0 : ℝ) 1, pairingIntegrand (rowMass p t k e) tau
      (p.b.toNat + c) (p.q.toNat - 1) z s) =
      weight t k z * (integrand {p with g := -e} 0 c z : ℂ) := by
  rcases hp with ⟨hn, hg, h2g, hb, hq, hh, hC⟩
  have hC0 : 0 ≤ p.C := by omega
  have hCN : (p.C.toNat : ℤ) = p.C := Int.toNat_of_nonneg hC0
  have hbN : (p.b.toNat : ℤ) = p.b := Int.toNat_of_nonneg (by omega)
  have hBN : (((p.b + (c : ℤ)).toNat : ℕ) : ℤ) = p.b + (c : ℤ) := Int.toNat_of_nonneg (by omega)
  have hB : (p.b + (c : ℤ)).toNat = p.b.toNat + c := by omega
  have hr := integrand_eq_rowDensity_inner_of_exponents (p := {p with g := -e})
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) 0 c z
  simp only [Nat.cast_zero, zero_sub, neg_neg, hB] at hr
  have heq : (fun s => pairingIntegrand (rowMass p t k e) tau (p.b.toNat + c)
      (p.q.toNat - 1) z s) = fun s =>
        (weight t k z * (rowDensity e (p.C.toNat + 1) p.h.toNat z : ℂ)) *
          (betaKernel (p.b.toNat + c) (p.q.toNat - 1) (tt z) s : ℂ) := by
    funext s
    exact pairingIntegrand_rowMass p (by omega) t k e _ _ z s
  rw [heq, integral_const_mul]
  have hi := integrable_betaKernel (p.b.toNat + c) (p.q.toNat - 1)
    ((le_abs_self _).trans (abs_tt_le_one z))
  have hc : (∫ s in Icc (0 : ℝ) 1, (betaKernel (p.b.toNat + c) (p.q.toNat - 1) (tt z) s : ℂ)) =
      ((∫ s in Icc (0 : ℝ) 1, betaKernel (p.b.toNat + c) (p.q.toNat - 1) (tt z) s : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hi
  rw [hc]
  have hinner : (∫ s in Icc (0 : ℝ) 1, betaKernel (p.b.toNat + c) (p.q.toNat - 1) (tt z) s) =
      innerBeta (p.b.toNat + c) (p.q.toNat - 1) (tt z) := by
    unfold innerBeta
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [hinner, hr]
  push_cast
  ring

/-- The moment of the row Cauchy transform is exactly the defining Beta pairing. -/
theorem rowCauchy_moment {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) (c : ℕ) :
    (∫ s in Icc (0 : ℝ) 1, rowCauchy p t k e (s : ℂ) *
      (s ^ (p.b.toNat + c) * (1 - s) ^ p.q.toNat : ℝ)) = moment p t k e c := by
  have hQcast : (p.q.toNat : ℤ) = p.q := Int.toNat_of_nonneg (by have := hp.2.2.2.2.1; omega)
  have hQ : p.q.toNat - 1 + 1 = p.q.toNat := by have := hp.2.2.2.2.1; omega
  have hleft : (∫ s in Icc (0 : ℝ) 1, rowCauchy p t k e (s : ℂ) *
      (s ^ (p.b.toNat + c) * (1 - s) ^ p.q.toNat : ℝ)) =
      ∫ s in Icc (0 : ℝ) 1, ∫ z, pairingIntegrand (rowMass p t k e) tau
        (p.b.toNat + c) (p.q.toNat - 1) z s := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    unfold rowCauchy cauchyAlong pairingIntegrand
    dsimp only
    rw [← integral_mul_const]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    rw [hQ]
    ring
  rw [hleft, ← integral_integral_swap (integrable_rowPairing hp t k e he he' c)]
  change (∫ z, ∫ s in Icc (0 : ℝ) 1, pairingIntegrand (rowMass p t k e) tau
    (p.b.toNat + c) (p.q.toNat - 1) z s) =
    ∫ z, weight t k z * (integrand {p with g := -e} 0 c z : ℂ)
  exact integral_congr_ae (ae_of_all _ (integral_pairingIntegrand_rowMass hp t k e c))

#print axioms rowCauchy_moment

end CatalanCore.Uniform.Decay.Machine.RH.Beta
