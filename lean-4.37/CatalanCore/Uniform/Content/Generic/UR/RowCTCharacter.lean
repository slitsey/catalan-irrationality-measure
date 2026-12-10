module

public import CatalanCore.Uniform.Content.Generic.HOL.CharTail
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! The coefficient laws of CT0 for the actual HOL Kronecker table. -/

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

private theorem rowCtKron_odd (D : ℤ) {n : ℕ} (hn : Odd n) :
    kron D n = jacobiSym D n := by
  have h : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (Nat.dvd_iff_mod_eq_zero.not.mpr (by rw [Nat.odd_iff.mp hn]; decide))
  simp [kron,h]

private theorem rowCtKron_even_zero (D : ℤ) (hD : D % 2 = 0) {n : ℕ}
    (hn : 0 < n) (he : 2 ∣ n) : kron D n = 0 := by
  have ht := Nat.prime_two.factorization_pos_of_dvd hn.ne' he
  simp [kron,kron2,hD,zero_pow ht.ne']

private theorem rowCtKron_oddJacobi (D : ℤ) (hD : D % 4 = 1) {n : ℕ} (hn : Odd n) :
    jacobiSym D n = jacobiSym (n : ℤ) D.natAbs := by
  rcases Int.natAbs_eq D with h | h
  · have hd : D.natAbs % 4 = 1 := by omega
    conv_lhs => rw [h]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hd hn
  · have hd : D.natAbs % 4 = 3 := by omega
    have ho : Odd D.natAbs := Nat.odd_iff.mpr (by omega)
    have hs : qrSign D.natAbs n = ZMod.χ₄ n := by
      rw [qrSign,ZMod.χ₄_nat_three_mod_four hd,jacobiSym.at_neg_one hn]
    conv_lhs => rw [h,jacobiSym.neg _ hn,jacobiSym.quadratic_reciprocity' ho hn]
    rw [qrSign.symm hn ho,← hs,← mul_assoc,← pow_two,qrSign.sq_eq_one ho hn,one_mul]

private theorem rowCtKron2_eq_jacobi (D : ℤ) (hD : D % 4 = 1) :
    kron2 D = jacobiSym 2 D.natAbs := by
  have ho : Odd D.natAbs := Nat.odd_iff.mpr (by
    rcases Int.natAbs_eq D with h | h <;> omega)
  have hD₂ : D % 2 ≠ 0 := by omega
  have hq₂ : D.natAbs % 2 ≠ 0 := by rw [Nat.odd_iff.mp ho]; decide
  simp only [jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight,kron2,if_neg hD₂,if_neg hq₂]
  rcases Int.natAbs_eq D with h | h <;> split_ifs <;> first | rfl | contradiction | omega

private theorem rowCtKron_oddDiscriminant (D : ℤ) (hD : D % 4 = 1) {n : ℕ}
    (hn : 0 < n) : kron D n = jacobiSym (n : ℤ) D.natAbs := by
  have ho : Odd (ordCompl[2] n) := Nat.odd_iff.mpr
    (Nat.mod_two_ne_zero.mp (Nat.dvd_iff_mod_eq_zero.not.mp
      (Nat.not_dvd_ordCompl Nat.prime_two hn.ne')))
  unfold kron
  rw [rowCtKron2_eq_jacobi D hD,rowCtKron_oddJacobi D hD ho,← jacobiSym.pow_left,
    ← jacobiSym.mul_left]
  change jacobiSym (((2 : ℕ) : ℤ)^n.factorization 2 * ((ordCompl[2] n : ℕ) : ℤ)) D.natAbs = _
  rw [← Nat.cast_pow,← Nat.cast_mul,Nat.ordProj_mul_ordCompl_eq_self]

/-- The denominator variable of the compiled Kronecker coefficient is
completely multiplicative on positive integers. -/
theorem rowCtKron_mul (D : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    kron D (a*b) = kron D a*kron D b := by
  have ha' := (Nat.ordCompl_pos 2 ha.ne').ne'
  have hb' := (Nat.ordCompl_pos 2 hb.ne').ne'
  change kron2 D ^ (a*b).factorization 2 * jacobiSym D (ordCompl[2] (a*b)) =
    (kron2 D ^ a.factorization 2 * jacobiSym D (ordCompl[2] a)) *
    (kron2 D ^ b.factorization 2 * jacobiSym D (ordCompl[2] b))
  rw [Nat.ordCompl_mul,jacobiSym.mul_right' D ha' hb',Nat.factorization_mul ha.ne' hb.ne',
    Finsupp.add_apply,pow_add]
  ring

/-- CT0 evaluates the stored coset coefficient at every positive index. -/
theorem rowCtChar_eq_kron (S : KroneckerTail) (hS : S.Covers) {n : ℕ} (hn : 0 < n) :
    S.char.value n = (kron S.D n : ℚ) := by
  have hq : 0 < S.q := Nat.pos_of_ne_zero (by
    exact fun h => hS.1 (Int.natAbs_eq_zero.mp h))
  change (if n % max S.q 1 = 0 then (if S.q ≤ 1 then 1 else 0)
    else (kron S.D (n % max S.q 1) : ℚ)) = _
  rw [max_eq_left hq]
  rcases hS.2.1 with hd | hd
  · obtain ⟨d,he⟩ := Int.dvd_of_emod_eq_zero hd
    have hperiod : S.q = 4*(S.D/4).natAbs := by
      change S.D.natAbs = _
      rw [he,Int.natAbs_mul,Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)] <;> rfl
    have hq₄ : 4 ≤ S.q := by omega
    have hq₂ : 2 ∣ S.q := ⟨2*(S.D/4).natAbs,by rw [hperiod]; ring⟩
    have hpar := Nat.mod_mod_of_dvd n hq₂
    by_cases heven : 2 ∣ n
    · rw [rowCtKron_even_zero S.D (by omega) hn heven]
      have hr : 2 ∣ n % S.q := Nat.dvd_iff_mod_eq_zero.mpr (hpar.trans (Nat.dvd_iff_mod_eq_zero.mp heven))
      by_cases h0 : n % S.q = 0
      · simp [h0,show ¬S.q ≤ 1 by omega]
      · simp [h0,rowCtKron_even_zero S.D (by omega) (Nat.pos_of_ne_zero h0) hr]
    · have ho : Odd n := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp (Nat.dvd_iff_mod_eq_zero.not.mp heven))
      have hor : Odd (n % S.q) := Nat.odd_iff.mpr (hpar.trans (Nat.odd_iff.mp ho))
      rw [if_neg hor.pos.ne',rowCtKron_odd S.D hor,rowCtKron_odd S.D ho]
      congr 1
      rw [← jacobiSym.div_four_left hd (Nat.odd_iff.mp hor),← jacobiSym.div_four_left hd (Nat.odd_iff.mp ho)]
      simpa only [← hperiod] using (jacobiSym.mod_right (S.D/4) ho).symm
  · have hj : jacobiSym (n : ℤ) S.q = jacobiSym ((n % S.q : ℕ) : ℤ) S.q := by
      rw [Int.natCast_emod]; exact jacobiSym.mod_left _ _
    rw [rowCtKron_oddDiscriminant S.D hd hn]
    change _ = (jacobiSym (n : ℤ) S.q : ℚ)
    rw [hj]
    by_cases h0 : n % S.q = 0
    · rw [if_pos h0,h0,Nat.cast_zero]
      by_cases h1 : S.q ≤ 1
      · rw [if_pos h1,show S.q = 1 by omega,jacobiSym.one_right,Int.cast_one]
      · rw [if_neg h1,jacobiSym.zero_left (by omega : 1 < S.q),Int.cast_zero]
    · rw [if_neg h0,rowCtKron_oddDiscriminant S.D hd (Nat.pos_of_ne_zero h0)]
      rfl

theorem rowCtChar_mul (S : KroneckerTail) (hS : S.Covers) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    S.char.value (a*b) = S.char.value a*S.char.value b := by
  rw [rowCtChar_eq_kron S hS (Nat.mul_pos ha hb),rowCtChar_eq_kron S hS ha,
    rowCtChar_eq_kron S hS hb,rowCtKron_mul S.D ha hb,Int.cast_mul]

theorem rowCtChar_one (S : KroneckerTail) (hS : S.Covers) : S.char.value 1 = 1 := by
  rw [rowCtChar_eq_kron S hS Nat.one_pos]
  simp [kron]

/-- At a prime, the Kronecker coefficient vanishes exactly at the
nonunits of the modulus. -/
theorem rowCtChar_prime_zero_iff (S : KroneckerTail) (hS : S.Covers) {p : ℕ} (hp : p.Prime) :
    S.char.value p = 0 ↔ p ∣ S.q := by
  rw [rowCtChar_eq_kron S hS hp.pos,Int.cast_eq_zero]
  rcases hp.eq_two_or_odd' with rfl | ho
  · simp only [kron,Nat.prime_two.factorization_self,pow_one,Nat.reduceDiv,jacobiSym.one_right,mul_one,kron2]
    have hD : S.D % 2 = 0 ↔ S.q % 2 = 0 := by
      change S.D % 2 = 0 ↔ S.D.natAbs % 2 = 0
      rcases Int.natAbs_eq S.D with h | h <;> omega
    rw [Nat.dvd_iff_mod_eq_zero,← hD]
    by_cases he : S.D % 2 = 0
    · simp [he]
    · simp only [if_neg he,iff_false]
      split_ifs <;> norm_num <;> omega
  · letI : NeZero p := ⟨hp.ne_zero⟩
    rw [rowCtKron_odd S.D ho,jacobiSym.eq_zero_iff_not_coprime,Int.gcd_eq_natAbs,Int.natAbs_natCast]
    change ¬ Nat.Coprime S.q p ↔ _
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,not_not]

end CatalanCore.Uniform.Content.Generic.UR
