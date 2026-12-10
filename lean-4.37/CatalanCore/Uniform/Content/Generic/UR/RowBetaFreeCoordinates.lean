module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Module.Pi

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial Finset

noncomputable section

variable {R : Type*} [CommRing R]

def betaCoefficientsIn (s : Finset ℕ) (f : s → R) : R[X] :=
  ∑ i : s, monomial i.val (f i)

theorem betaCoefficientsIn_coeff (s : Finset ℕ) (f : s → R) (i : ℕ) :
    (betaCoefficientsIn s f).coeff i = if h : i ∈ s then f ⟨i,h⟩ else 0 := by
  classical
  rw [betaCoefficientsIn, finsetSum_coeff]
  by_cases h : i ∈ s
  · rw [dif_pos h, sum_eq_single ⟨i,h⟩]
    · simp
    · intro j _ hne
      have hj : j.val ≠ i := fun hval => hne (Subtype.ext hval)
      simp [coeff_monomial, Ne.symm hj]
    · simp
  · rw [dif_neg h]
    apply sum_eq_zero
    intro j _
    have hj : j.val ≠ i := fun he => h (he ▸ j.property)
    simp [coeff_monomial, Ne.symm hj]

def betaFreeU (A C : ℕ) (u : Finset.Ico (A+1) C → R) : R[X] :=
  betaCoefficientsIn (Finset.Ico (A+1) C) u

def betaFreeS (A L C : ℕ) (φ : R[X]) (u : Finset.Ico (A+1) C → R)
    (s : Finset.Ico (L-1) C → R) : R[X] :=
  betaCoefficientsIn (Finset.Ico A (L-1)) (fun j => (φ * betaFreeU A C u).coeff (j.val+1)) +
  betaCoefficientsIn (Finset.Ico (L-1) C) s

/-- The polynomial contact equation fixes exactly the low S
coefficients. The high coordinates are independent of the choice of φ. -/
theorem betaFreeS_contact (A L C : ℕ) (φ : R[X]) (u : Finset.Ico (A+1) C → R)
    (s : Finset.Ico (L-1) C → R) :
    (X : R[X])^L ∣ X * betaFreeS A L C φ u s - φ * betaFreeU A C u := by
  have hu : (X : R[X])^(A+1) ∣ betaFreeU A C u := by
    rw [X_pow_dvd_iff]
    intro i hi
    have hn : i ∉ Finset.Ico (A+1) C := fun h => (not_le_of_gt hi) (mem_Ico.mp h).1
    simp [betaFreeU, betaCoefficientsIn_coeff, hn]
  have hφ : (X : R[X])^(A+1) ∣ φ * betaFreeU A C u := dvd_mul_of_dvd_right hu _
  rw [X_pow_dvd_iff] at hφ ⊢
  intro i hi
  rcases i with _ | i
  · simp [hφ 0 (by omega)]
  rw [coeff_sub, coeff_X_mul]
  have hh : i ∉ Finset.Ico (L-1) C := fun h => by have := (mem_Ico.mp h).1; omega
  by_cases h : A ≤ i
  · have hm : i ∈ Finset.Ico A (L-1) := mem_Ico.mpr ⟨h, by omega⟩
    simp [betaFreeS, betaCoefficientsIn_coeff, hh, hm, Nat.succ_eq_add_one]
  · have hn : i ∉ Finset.Ico A (L-1) := fun h' => h (mem_Ico.mp h').1
    have hz := hφ (i+1) (by omega)
    simp [betaFreeS, betaCoefficientsIn_coeff, hh, hn, hz, Nat.succ_eq_add_one]

theorem betaFreeS_high (A L C : ℕ) (φ : R[X]) (u : Finset.Ico (A+1) C → R)
    (s : Finset.Ico (L-1) C → R) (i : Finset.Ico (L-1) C) :
    (betaFreeS A L C φ u s).coeff i.val = s i := by
  have h : i.val ∉ Finset.Ico A (L-1) := fun h =>
    (not_le_of_gt (mem_Ico.mp h).2) (mem_Ico.mp i.property).1
  simp [betaFreeS, betaCoefficientsIn_coeff, h, i.property]

theorem betaFreeU_coord (A C : ℕ) (u : Finset.Ico (A+1) C → R) (i : Finset.Ico (A+1) C) :
    (betaFreeU A C u).coeff i.val = u i := by
  simp [betaFreeU, betaCoefficientsIn_coeff, i.property]

theorem betaFreeCoordinates_unique (A L C : ℕ) (φ S U : R[X])
    (hs : ∀ j ∉ Finset.Ico A C, S.coeff j = 0)
    (hu : ∀ j ∉ Finset.Ico (A+1) C, U.coeff j = 0)
    (hc : (X : R[X])^L ∣ X*S - φ*U) :
    let u : Finset.Ico (A+1) C → R := fun i => U.coeff i.val
    let s : Finset.Ico (L-1) C → R := fun i => S.coeff i.val
    U = betaFreeU A C u ∧ S = betaFreeS A L C φ u s := by
  let u : Finset.Ico (A+1) C → R := fun i => U.coeff i.val
  have heu : U = betaFreeU A C u := by
    ext j
    by_cases h : j ∈ Finset.Ico (A+1) C
    · simp [betaFreeU, betaCoefficientsIn_coeff, h, u]
    · simp [betaFreeU, betaCoefficientsIn_coeff, h, hu j h]
  refine ⟨heu, ?_⟩
  ext j
  by_cases hh : j ∈ Finset.Ico (L-1) C
  · exact (betaFreeS_high A L C φ u (fun i => S.coeff i.val) ⟨j,hh⟩).symm
  · by_cases hl : j ∈ Finset.Ico A (L-1)
    · have hz := (X_pow_dvd_iff.mp hc) (j+1) (by have := (mem_Ico.mp hl).2; omega)
      rw [coeff_sub, coeff_X_mul, sub_eq_zero] at hz
      rw [heu] at hz
      simpa [betaFreeS, betaCoefficientsIn_coeff, hh, hl] using hz
    · have hn : j ∉ Finset.Ico A C := by
        intro hj
        obtain ⟨hl', hC⟩ := mem_Ico.mp hj
        by_cases hz : j < L-1
        · exact hl (mem_Ico.mpr ⟨hl', hz⟩)
        · exact hh (mem_Ico.mpr ⟨le_of_not_gt hz, hC⟩)
      simp [betaFreeS, betaCoefficientsIn_coeff, hh, hl, hs j hn]

end

end CatalanCore.Uniform.Content.Generic.UR
