module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CancelH
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Polynomial Complex Set CoverAux

private theorem pow_dvd_product {f P Q : Polynomial ℝ} {a b : ℕ}
    (hP : f^a∣P) (hQ : f^b∣Q) : f^(a+b)∣P*Q := by
  rw [pow_add]
  exact mul_dvd_mul hP hQ

private theorem critical_power_dvd {f P Q : Polynomial ℝ} {b n : ℕ} (hb : 0<b)
    (hQ : f^(2*b)∣Q) (hP : f^n∣P) : f^(2*b+n-1)∣2*Q*P.derivative-P*Q.derivative := by
  have hPd := pow_sub_one_dvd_derivative_of_pow_dvd hP
  have hQd := pow_sub_one_dvd_derivative_of_pow_dvd hQ
  have h1 : f^(2*b+n-1)∣Q*P.derivative :=
    (pow_dvd_pow f (show 2*b+n-1≤2*b+(n-1) by omega)).trans (pow_dvd_product hQ hPd)
  have h2 : f^(2*b+n-1)∣P*Q.derivative :=
    (pow_dvd_pow f (show 2*b+n-1≤n+(2*b-1) by omega)).trans (pow_dvd_product hP hQd)
  have h1' : f^(2*b+n-1)∣2*Q*P.derivative := by
    simpa only [mul_assoc] using h1.mul_left 2
  exact h1'.sub h2

/-- Every repeated real pole cancels with its full structural multiplicity,
even when H also vanishes at that pole. No coprimality hypothesis is needed. -/
theorem repeated_pole_divides (d : Data) (h : d.Admissible) (q : ℝ) (m : ℕ) (hm : 0<m)
    (hE : (X-C q)^(2*m)∣d.E) : (X-C q)^(2*m-1)∣reducedCritical d := by
  let f : Polynomial ℝ := X-C q
  let n : ℕ := d.H.rootMultiplicity q
  let Δ : Polynomial ℝ := d.N^2-d.E
  have hH : d.H≠0 := by
    intro hz
    have ht := h.H_tip
    simp [hz,CoverAux.eval] at ht
  have hN : d.N≠0 := by
    intro hz
    have ht := h.tip_mark
    have hp := d.piValue_ne_zero h.η_pos I_mem_upper
    simp [hz,CoverAux.eval] at ht
    exact hp ht.symm
  have hΔ : f^(2*n)∣Δ := by
    have hd := pow_dvd_pow_of_dvd (d.H.pow_rootMultiplicity_dvd q) 2
    have hc : Δ=C d.A*d.H^2*reducedCharacteristic d := by
      dsimp [Δ,reducedCharacteristic]
      linear_combination h.characteristic
    rw [hc]
    have hpow : f^(2*n)∣d.H^2 := by
      convert hd using 1
      dsimp [f,n]
      rw [←pow_mul,Nat.mul_comm]
    exact (hpow.mul_left (C d.A)).mul_right (reducedCharacteristic d)
  have hlowE : f^(2*min n m)∣d.E :=
    (pow_dvd_pow f (Nat.mul_le_mul_left 2 (min_le_right n m))).trans hE
  have hlowΔ : f^(2*min n m)∣Δ :=
    (pow_dvd_pow f (Nat.mul_le_mul_left 2 (min_le_left n m))).trans hΔ
  have hN2 : f^(2*min n m)∣d.N^2 := by
    have he := hlowE.add hlowΔ
    convert he using 1 <;> dsimp [Δ] <;> ring
  have hmult := (le_rootMultiplicity_iff (pow_ne_zero 2 hN)).mpr hN2
  rw [pow_two,rootMultiplicity_mul (mul_ne_zero hN hN)] at hmult
  have hNpow : f^(min n m)∣d.N :=
    (le_rootMultiplicity_iff hN).mp (by omega)
  have he : 2*d.E*d.N.derivative-d.N*d.E.derivative=
      -(2*Δ*d.N.derivative-d.N*Δ.derivative) := by
    dsimp [Δ]
    simp only [derivative_sub,derivative_pow]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Polynomial.C_ofNat]
    ring
  have hcrit : f^(n+(2*m-1))∣2*d.E*d.N.derivative-d.N*d.E.derivative := by
    by_cases hnm : n≤m
    · have hp := critical_power_dvd hm hE hNpow
      rw [min_eq_left hnm] at hp
      exact (pow_dvd_pow f (by omega : n+(2*m-1)≤2*m+n-1)).trans hp
    · have hmn : m<n := by omega
      have hp := critical_power_dvd (show 0<n by omega) hΔ hNpow
      rw [min_eq_right hmn.le] at hp
      rw [he]
      exact ((pow_dvd_pow f (by omega : n+(2*m-1)≤2*n+m-1)).trans hp).neg_right
  by_cases hT : reducedCritical d=0
  · rw [hT]
    exact dvd_zero _
  · rw [←cancel_H_polynomial d h] at hcrit
    have hc := (le_rootMultiplicity_iff (mul_ne_zero hH hT)).mpr hcrit
    rw [rootMultiplicity_mul (mul_ne_zero hH hT)] at hc
    apply (le_rootMultiplicity_iff hT).mp
    dsimp [n] at hc
    omega

#print axioms repeated_pole_divides
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
