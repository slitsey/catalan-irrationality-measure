module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolPolynomials
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolJetPackets
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaTaylorContact
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric OAI.InternalCatalan

section

variable {p : ℕ} [hp : Fact p.Prime]

private theorem betaPoolPlusRoot (F : (ZMod p)[X]) (B m : ℕ) (hB : F.natDegree < B*p)
    (hcomplete : ∀ i < m/p, ∀ s : Fin p,
      ∑ u : Fin B, (u.val.choose i : ZMod p) * F.coeff (p*u+s) = 0)
    (hpartial : ∀ t : Fin (m%p), ∑ s : Fin p, (s.val : ZMod p)^t.val *
      (∑ u : Fin B, (u.val.choose (m/p) : ZMod p) * F.coeff (p*u+s)) = 0) :
    (X-C (1 : ZMod p))^m ∣ F := by
  have h := (betaPlusJet_blocks F B (m/p) (m%p) (Nat.mod_lt _ hp.out.pos) hB).mpr
    (fun i j hj => by
      rcases hj with hold | ⟨rfl, hj⟩
      · simp only [hcomplete i hold, mul_zero, sum_const_zero]
      · exact betaPoolBinomialMoment _ hpartial j hj)
  rwa [Nat.add_comm, Nat.mod_add_div] at h

private theorem betaPoolFlipPlus {F : (ZMod p)[X]} {m : ℕ}
    (h : (X-C (1 : ZMod p))^m ∣ F) : (1-X)^m ∣ F := by
  obtain ⟨Q,rfl⟩ := h
  refine ⟨(-1)^m*Q, ?_⟩
  rw [show X-C (1 : ZMod p) = (1-X)*(-1) by simp only [map_one]; ring, mul_pow, mul_assoc]

private theorem betaPoolPolynomial_degree (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (hA : P.A 1+1 ≤ P.L 1) :
    (betaPoolPolynomialF P v).natDegree < (P.H 1+1)*p ∧
    (betaPoolPolynomialG P v).natDegree < (P.H 1+1)*p := by
  have hH : P.H 1+p ≤ (P.H 1+1)*p := by
    rw [Nat.add_mul,Nat.one_mul]
    have he := Nat.mul_le_mul_left (P.H 1) (Nat.succ_le_of_lt hp.out.pos)
    omega
  have hl (F : (ZMod p)[X]) (h : ∀ j ≥ P.H 1+p, F.coeff j = 0) :
      F.natDegree < (P.H 1+1)*p := by
    by_cases hF : F = 0
    · simp [hF,hp.out.pos]
    · by_contra! hd
      exact leadingCoeff_ne_zero.mpr hF (coeff_natDegree.symm.trans (h _ (hH.trans hd)))
  constructor
  · exact hl _ (fun j hj => betaPoolPolynomialF_support P v hv hA j (fun h => (not_lt_of_ge hj) (mem_Ico.mp h).2))
  · exact hl _ (fun j hj => betaPoolPolynomialG_support P v hv j (fun h => by have := (mem_Ico.mp h).2; omega))

/-- The paired polynomial roots follow from the complete local Taylor
rows and the remaining global packets. -/
theorem betaPoolPolynomial_roots (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : v ∈ (betaActualJetMatrix P p).mulVecLin.ker) (hp₂ : p ≠ 2) (hA : P.A 1+1 ≤ P.L 1) :
    ((1-X)^(P.h 1)*oddPrimeWeight p ∣ betaPoolPolynomialF P v) ∧
      ((1-X)^(P.h 1) ∣ betaPoolPolynomialG P v) := by
  let m := (p-1)/2
  let B := P.H 1+1
  let F := betaPoolPolynomialF P v
  let G := betaPoolPolynomialG P v
  let row := fun s : Fin p => fun a => v (s,a)
  have hlocal (s : Fin p) : betaPoolLocalZero P s (row s) :=
    ((betaActualJetKernel_iff P p v).mp hv).1 s
  obtain ⟨hF,hG⟩ := betaPoolPolynomial_degree P v hlocal hA
  have hf (i : ℕ) (s : Fin p) :
      (∑ u : Fin B, (u.val.choose i : ZMod p)*F.coeff (p*u+s)) = betaPoolPlusF P p i (row s) := by
    simp only [F,Nat.mul_comm p, betaPoolPolynomialF_coeff P v hlocal, betaPoolPlusF,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Fin.sum_univ_eq_sum_range (fun u : ℕ => (u.choose i : ZMod p)*betaPoolPhi P p u (row s)) B
  have hg (i : ℕ) (s : Fin p) :
      (∑ u : Fin B, (u.val.choose i : ZMod p)*G.coeff (p*u+s)) = betaPoolPlusG P p i (row s) := by
    simp only [G,Nat.mul_comm p, betaPoolPolynomialG_coeff P v hlocal, betaPoolPlusG,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Fin.sum_univ_eq_sum_range (fun u : ℕ => (u.choose i : ZMod p)*betaPoolGamma P p u (row s)) B
  have hminus (s : Fin p) :
      (∑ u : Fin B, (-1 : ZMod p)^u.val*F.coeff (p*u+s)) = betaPoolMinusF P p (row s) := by
    simp only [F,Nat.mul_comm p,betaPoolPolynomialF_coeff P v hlocal,betaPoolMinusF,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    exact Fin.sum_univ_eq_sum_range (fun u : ℕ => (-1 : ZMod p)^u*betaPoolPhi P p u (row s)) B
  have ho (i : Fin 4) :
      betaActualJetOrder P p i = ![p-P.q 1%p,(P.h 1+m)%p,P.h 1%p,m] i := by
    have he (a : ℕ) : a%p ≤ p := (Nat.mod_lt _ hp.out.pos).le
    have hm : (p-1)/2 ≤ p := by omega
    fin_cases i <;> simp [betaActualJetOrder,betaFiniteBounds,m,Nat.sub_sub_self,he,hm]
  have h₁ := betaPoolPacketMoments P v hv (1 : Fin 4)
  have h₂ := betaPoolPacketMoments P v hv (2 : Fin 4)
  have h₃ := betaPoolPacketMoments P v hv (3 : Fin 4)
  rw [ho] at h₁ h₂ h₃
  norm_num [betaActualPoolCovector,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three] at h₁ h₂ h₃
  have hrF : (X-C (1 : ZMod p))^(P.h 1+m) ∣ F := by
    apply betaPoolPlusRoot F B (P.h 1+m) hF
    · intro i hi s
      rw [hf]
      exact betaPoolLocalZero_common (hlocal s) (.inr (.inl ⟨i,hi⟩))
    · intro t
      simp only [hf]
      exact h₁ t
  have hrG : (X-C (1 : ZMod p))^(P.h 1) ∣ G := by
    apply betaPoolPlusRoot G B (P.h 1) hG
    · intro i hi s
      rw [hg]
      exact betaPoolLocalZero_common (hlocal s) (.inr (.inr ⟨i,hi⟩))
    · intro t
      simp only [hg]
      exact h₂ t
  have hrM : (X - C (-1 : ZMod p))^m ∣ F := by
    rw [betaTaylor_dvd_iff]
    intro j hj
    have hm : m < p := by dsimp [m]; have := hp.out.pos; omega
    let t : Fin p := ⟨j,hj.trans hm⟩
    change (taylor (-1) F).coeff t.val = 0
    rw [betaDigitTaylor_minus F B t hF]
    simp only [hminus]
    exact betaPoolMinusMoment _ h₃ t hj
  refine ⟨?_, betaPoolFlipPlus hrG⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.out.ne_one)
  have hc : IsCoprime (X - C (1 : ZMod p)) (X-C (-1 : ZMod p)) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    exact (show (1 : ZMod p) - (-1) ≠ 0 by simpa [show (1 : ZMod p)+1 = 2 by ring] using htwo).isUnit
  obtain ⟨Q,hQ⟩ := (hc.pow_left.pow_right).mul_dvd hrF hrM
  refine ⟨(-1)^(P.h 1+m)*Q, ?_⟩
  change F = ((1-X)^(P.h 1)*oddPrimeWeight p)*((-1)^(P.h 1+m)*Q)
  unfold oddPrimeWeight
  change F = ((1-X)^(P.h 1)*(1-X^2)^m)*((-1)^(P.h 1+m)*Q)
  rw [show (1-X^2 : (ZMod p)[X]) = (1-X)*(X+1) by ring, mul_pow,
    ← mul_assoc ((1-X)^(P.h 1)) ((1-X)^m) ((X+1)^m), ← pow_add]
  rw [hQ, show X-C (1 : ZMod p) = (1-X)*(-1) by simp only [map_one]; ring,
    show X-C (-1 : ZMod p) = X+1 by simp, mul_pow]
  change ((1-X)^(P.h 1+m)*(-1)^(P.h 1+m))*(X+1)^m*Q = _
  ring

end

end CatalanCore.Uniform.Content.Generic.UR
