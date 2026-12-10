module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaFreeCoordinates
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset

section

variable {K : Type*} [Field K]

/-- A polynomial with an invertible constant coefficient cannot
create extra initial zeros in a polynomial product. -/
theorem betaXpow_dvd_of_mul {f g : K[X]} {a : ℕ} (hf : f.coeff 0 ≠ 0)
    (h : X^a ∣ f*g) : X^a ∣ g := by
  induction a generalizing g with
  | zero => simp
  | succ a ih =>
    have hz := (X_pow_dvd_iff.mp h) 0 (Nat.zero_lt_succ a)
    simp only [coeff_zero_eq_eval_zero, eval_mul, mul_eq_zero] at hz
    rw [coeff_zero_eq_eval_zero] at hf
    have hX : (X : K[X]) ∣ g := by
      rw [← pow_one (X : K[X]), X_pow_dvd_iff]
      intro i hi
      have hi' : i = 0 := by omega
      subst i
      rw [coeff_zero_eq_eval_zero]
      exact hz.resolve_left hf
    obtain ⟨g',rfl⟩ := hX
    rw [pow_succ', mul_left_comm f X, mul_dvd_mul_iff_left X_ne_zero] at h
    rw [pow_succ', mul_dvd_mul_iff_left X_ne_zero]
    exact ih h

theorem betaWindowSupport_iff {f : K[X]} {a b : ℕ} :
    (∀ i ∉ Finset.Ico a b, f.coeff i = 0) ↔
      X^a ∣ f ∧ (f = 0 ∨ f.natDegree < b) := by
  constructor
  · intro h
    constructor
    · rw [X_pow_dvd_iff]
      exact fun j hj => h j (fun hj' => (not_le_of_gt hj) (Finset.mem_Ico.mp hj').1)
    · by_cases hz : f = 0
      · exact Or.inl hz
      · exact Or.inr (by
          by_contra! hd
          exact (leadingCoeff_ne_zero.mpr hz) (h _ (fun hi => (not_lt_of_ge hd) (Finset.mem_Ico.mp hi).2)))
  · rintro ⟨ha,hb⟩ i hi
    by_cases hia : i < a
    · exact X_pow_dvd_iff.mp ha _ hia
    · have hib : b ≤ i := by
        by_contra! h
        exact hi (Finset.mem_Ico.mpr ⟨by omega,h⟩)
      rcases hb with rfl | hd
      · simp
      · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le hib)

theorem betaWindowSupport_remove_factor {f g : K[X]} {a b c d : ℕ}
    (hf : f.coeff 0 ≠ 0) (hdeg : f.natDegree = d)
    (h : ∀ j ∉ Finset.Ico (a+c) (b+c+d), (X^c*f*g).coeff j = 0) :
    ∀ j ∉ Finset.Ico a b, g.coeff j = 0 := by
  apply betaWindowSupport_iff.mpr
  have hs := betaWindowSupport_iff.mp h
  constructor
  · have h' : X^a ∣ f*g := by
      have hh := hs.1
      rw [pow_add, mul_comm (X^a) (X^c), mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at hh
      exact hh
    exact betaXpow_dvd_of_mul hf h'
  · by_cases hg : g = 0
    · exact Or.inl hg
    · have hf' : f ≠ 0 := by intro eq; simp [eq] at hf
      have hxc : (X : K[X])^c ≠ 0 := pow_ne_zero _ X_ne_zero
      have hne : X^c*f*g ≠ 0 := mul_ne_zero (mul_ne_zero hxc hf') hg
      have hb := hs.2.resolve_left hne
      rw [natDegree_mul (mul_ne_zero hxc hf') hg, natDegree_mul hxc hf', natDegree_X_pow, hdeg] at hb
      exact Or.inr (by omega)

/-- The equivalent forward statement gives the lower support and
upper degree of a smoothed row or digit row. -/
theorem betaWindowSupport_add_factor {f g : K[X]} {a b c d : ℕ} (hdeg : f.natDegree ≤ d)
    (h : ∀ j ∉ Finset.Ico a b, g.coeff j = 0) :
    ∀ j ∉ Finset.Ico (a+c) (b+c+d), (X^c*f*g).coeff j = 0 := by
  apply betaWindowSupport_iff.mpr
  have hs := betaWindowSupport_iff.mp h
  constructor
  · rw [pow_add, mul_comm (X^a) (X^c), mul_assoc,
      mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
    exact dvd_mul_of_dvd_right hs.1 _
  · rcases hs.2 with rfl | hd
    · exact Or.inl (by simp)
    · have he := (natDegree_mul_le : (X^c*f*g).natDegree ≤ (X^c*f).natDegree+g.natDegree)
      have hxc := (natDegree_mul_le : (X^c*f).natDegree ≤ (X^c : K[X]).natDegree+f.natDegree)
      rw [natDegree_X_pow] at hxc
      exact Or.inr (by omega)

end

end CatalanCore.Uniform.Content.Generic.UR
