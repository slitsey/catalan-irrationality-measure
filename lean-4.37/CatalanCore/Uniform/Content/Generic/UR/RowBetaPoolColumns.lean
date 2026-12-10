module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolPolynomials
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaPoolJetPackets
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDigitKernel
public import CatalanCore.Uniform.Content.Generic.UR.RowBetaJetBound

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset CatalanMeasure.Parametric OAI.InternalCatalan
open scoped fwdDiff

section

variable {p : ℕ} [hp : Fact p.Prime]

private theorem betaPoolMoment_tooth (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (j : ℕ) (s : Fin p) :
    betaPoolMoment P p j (fun a => v (s,a)) =
      betaToothPair (P.H 1) p (j*p+s.val) (betaPoolPolynomialF P v) (betaPoolPolynomialG P v) := by
  have hdiv : (j*p+s.val)/p = j := by
    rw [Nat.mul_comm j p, Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt s.isLt, add_zero]
  have hmod : (j*p+s.val)%p = s.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt s.isLt]
  simp only [betaPoolMoment, betaToothPair, hdiv,hmod,betaPoolPolynomialF_coeff P v hv,
    betaPoolPolynomialG_coeff P v hv, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp only [mul_comm (palindromicRatResidue p _)]

theorem betaPoolPi_tooth (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : ∀ s, betaPoolLocalZero P s (fun a => v (s,a))) (hn : p ≤ P.n 1)
    (j : ℕ) (s : Fin p) (hb : P.b 1 ≤ j*p+s.val)
    (hL : (j+P.q 1/p)*p+s.val < P.L 1) :
    let f := fun i => betaToothPair (P.H 1) p i (betaPoolPolynomialF P v) (betaPoolPolynomialG P v)
    betaPoolPi P p (fun a => v (s,a)) =
      (-1 : ZMod p)^(P.q 1/p) * (Δ_[p]^[P.q 1/p] f) (j*p+s.val) := by
  let f := fun i => betaToothPair (P.H 1) p i (betaPoolPolynomialF P v) (betaPoolPolynomialG P v)
  let q := P.q 1/p
  have h := betaPoolLocalColumn_eq (hv s) hn hb hL
  simp only [betaPoolColumn, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, betaPoolMoment_tooth P v hv, sub_eq_zero] at h
  change _ = (-1 : ZMod p)^q * (Δ_[p]^[q] f) (j*p+s.val)
  rw [← h, betaFilter_forwardDiff (fun i => f (i*p+s.val))]
  congr 1
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro i _
  congr 1
  simp only [nsmul_eq_mul, mul_one]
  rw [Nat.add_mul]
  ac_rfl

private def betaPoolResidueEquiv : Fin p ≃ ZMod p where
  toFun s := (s.val : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv s := Fin.ext (ZMod.val_natCast_of_lt s.isLt)
  right_inv z := ZMod.natCast_zmod_val z

theorem betaPoolPolynomial_filter (P : Parameters)
    (v : (Fin p × BetaPoolCoordinate P p) → ZMod p)
    (hv : v ∈ (betaActualJetMatrix P p).mulVecLin.ker) (hp₂ : p ≠ 2) (hn : p ≤ P.n 1) :
    ∀ k < P.n 1, ∑ t ∈ range (P.q 1+1),
      (-1 : ZMod p)^t * (P.q 1).choose t *
        betaToothPair (P.H 1) p (P.b 1+k+t) (betaPoolPolynomialF P v) (betaPoolPolynomialG P v) = 0 := by
  let f := fun i => betaToothPair (P.H 1) p i (betaPoolPolynomialF P v) (betaPoolPolynomialG P v)
  let q := P.q 1/p
  let r := P.q 1%p
  let e : Fin p ≃ ZMod p := betaPoolResidueEquiv
  let π := fun s : Fin p => betaPoolPi P p (fun a => v (s,a))
  have hl (s : Fin p) : betaPoolLocalZero P s (fun a => v (s,a)) :=
    ((betaActualJetKernel_iff P p v).mp hv).1 s
  have horder : betaActualJetOrder P p 0 = p-r := by
    simp [betaActualJetOrder,betaFiniteBounds,r]
  have hjet := betaPoolPacketMoments P v hv (0 : Fin 4)
  rw [horder] at hjet
  have hπ : ∀ j < p-r, ∑ x : ZMod p, π (e.symm x) * x^j = 0 := by
    intro j hj
    rw [← Equiv.sum_comp e (fun x => π (e.symm x) * x^j)]
    simp only [Equiv.symm_apply_apply]
    have hh := hjet ⟨j,hj⟩
    norm_num [betaActualPoolCovector] at hh
    simpa only [π, e, betaPoolResidueEquiv, Equiv.coe_fn_mk, mul_comm] using hh
  obtain ⟨Q,hQ,hEval⟩ := (betaJet_degree_iff _ (Nat.sub_le p r)).mp hπ
  have hr : r ≤ p := (Nat.mod_lt _ hp.out.pos).le
  rw [Nat.sub_sub_self hr] at hQ
  change ∀ k < P.n 1, ∑ t ∈ range (P.q 1+1), (-1 : ZMod p)^t * ((P.q 1).choose t : ZMod p) *
    f (P.b 1+k+t) = 0
  apply (betaColumnPolynomial_iff f (P.b 1) (P.n 1) (P.q 1) hp₂).mpr
  have hdeg : (C ((-1 : ZMod p)^q)*Q).degree = Q.degree :=
    degree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine ⟨C ((-1 : ZMod p)^q)*Q, hdeg.symm ▸ hQ, ?_⟩
  intro i hi
  let a := P.b 1+i
  let j := a/p
  let s : Fin p := ⟨a%p,Nat.mod_lt _ hp.out.pos⟩
  have ha : a = j*p+s.val := by
    dsimp [j,s]
    rw [Nat.mul_comm (a/p) p, Nat.add_comm, Nat.mod_add_div]
  have hL : (j+q)*p+s.val < P.L 1 := by
    rw [Nat.add_mul, add_right_comm (j*p) (q*p) s.val, ← ha]
    have hq := Nat.mod_add_div (P.q 1) p
    rw [Nat.mul_comm p (P.q 1/p)] at hq
    unfold Parameters.L
    change i < P.n 1+r at hi
    dsimp [a,q,r] at *
    omega
  have heval : Q.eval (a : ZMod p) = π s := by
    have he : (a : ZMod p) = e s := by
      conv_lhs => rw [ha]
      simp [e,betaPoolResidueEquiv,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self]
    simpa only [he,Equiv.symm_apply_apply] using hEval (a : ZMod p)
  have hpi := betaPoolPi_tooth P v hl hn j s (by rw [← ha]; exact Nat.le_add_right _ _) hL
  change π s = (-1 : ZMod p)^q * (Δ_[p]^[q] f) (j*p+s.val) at hpi
  rw [← ha] at hpi
  change (Δ_[p]^[q] f) a = (C ((-1 : ZMod p)^q)*Q).eval (a : ZMod p)
  rw [eval_mul, eval_C, heval, hpi, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

end

end CatalanCore.Uniform.Content.Generic.UR
