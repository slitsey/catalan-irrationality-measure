module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaTaylorDigits
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset

theorem betaTaylor_dvd_iff {K : Type*} [CommRing K] (F : K[X]) (a : K) (m : ℕ) :
    (X - C a)^m ∣ F ↔ ∀ j < m, (taylor a F).coeff j = 0 := by
  rw [← X_pow_dvd_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨taylor a Q, ?_⟩
    rw [hQ, taylor_mul, taylor_pow, taylor_X_sub_C]
  · rintro ⟨Q, hQ⟩
    refine ⟨taylor (-a) Q, ?_⟩
    have h := congrArg (taylor (-a)) hQ
    simpa [taylor_taylor, taylor_X, sub_eq_add_neg] using h

/-- The minus-node Taylor rows use the parity of the tooth index.
No reciprocal signs are needed when the lower digit is too small. -/
theorem betaDigitTaylor_minus {p : ℕ} [hp : Fact p.Prime] (F : (ZMod p)[X])
    (B : ℕ) (j : Fin p) (hB : F.natDegree < B*p) :
    (taylor (-1) F).coeff j =
      ∑ s : Fin p, (s.val.choose j : ZMod p) * (-1 : ZMod p)^(s.val-j.val) *
        ∑ u : Fin B, (-1 : ZMod p)^u.val * F.coeff (p*u+s) := by
  rw [betaTaylorCoeff F (-1) _ _ hB]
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
  rw [hidx, show j.val = p*0+j.val by simp, betaChoose_digit _ _ _ _ s.isLt j.isLt]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, zero_add]
  by_cases hj : j.val ≤ s.val
  · rw [show p*u.val + s.val - j.val = p*u.val+(s.val-j.val) by omega, pow_add,
      pow_mul, ZMod.pow_card]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : s.val < j.val)]
    simp

/-- The complete lower teeth of a plus-node packet are exactly its
Taylor coefficients in the corresponding blocks of length p. -/
theorem betaPlusJet_blocks {p : ℕ} [hp : Fact p.Prime] (F : (ZMod p)[X])
    (B i r : ℕ) (hr : r < p) (hB : F.natDegree < B*p) :
    (X - C (1 : ZMod p))^(p*i+r) ∣ F ↔
      ∀ v (j : Fin p), v < i ∨ (v = i ∧ j.val < r) →
        (∑ s : Fin p, (s.val.choose j : ZMod p) *
          ∑ u : Fin B, (u.val.choose v : ZMod p) * F.coeff (p*u+s)) = 0 := by
  rw [betaTaylor_dvd_iff]
  constructor
  · intro hf v j hv
    rw [← betaDigitTaylor_plus F B v j hB]
    apply hf
    rcases hv with hv | ⟨rfl,hj⟩
    · have hm : p*(v+1) ≤ p*i := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      have hj := j.isLt
      omega
    · omega
  · intro h d hd
    let v := d/p
    let j : Fin p := ⟨d%p, Nat.mod_lt _ hp.out.pos⟩
    have hd' : d = p*v+j := by simpa [v,j,Nat.add_comm] using (Nat.mod_add_div d p).symm
    rw [hd', betaDigitTaylor_plus F B v j hB]
    apply h
    by_cases hv : v < i
    · exact Or.inl hv
    · have hv' : v ≤ i := by
        by_contra hne
        have hm : p*(i+1) ≤ p*v := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      have he : v = i := by omega
      have hj : j.val < r := by rw [he] at hd'; omega
      exact Or.inr ⟨he,hj⟩

end CatalanCore.Uniform.Content.Generic.UR
