module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CatalanCore.GNV

open Polynomial

/-- A monic integral polynomial whose reduction mod a prime is separable (derivative Bézout
identity) is separable over `ℚ`. -/
theorem separable_rat_of_mod {ℓ : ℕ} [Fact ℓ.Prime] (f : ℤ[X]) (hf : f.Monic)
    (hsep : (f.map (Int.castRingHom (ZMod ℓ))).Separable) :
    (f.map (Int.castRingHom ℚ)).Separable := by
  let μ := Int.castRingHom (ZMod ℓ)
  let η := Int.castRingHom ℚ
  have hη : Function.Injective η := Int.cast_injective
  set m := f.natDegree with hm
  set n := f.derivative.natDegree with hn
  let d := f.resultant f.derivative m n
  have hfm : (f.map μ).Monic := hf.map μ
  have hdeg : (f.map μ).natDegree = m := hf.natDegree_map μ
  have hcop : IsCoprime (f.map μ) (f.map μ).derivative := hsep
  have hunit := (isUnit_resultant_iff_isCoprime hfm).mpr hcop
  have hle : (f.map μ).derivative.natDegree ≤ n := by
    rw [derivative_map]
    exact natDegree_map_le
  obtain ⟨k, hk⟩ : ∃ k, n = (f.map μ).derivative.natDegree + k :=
    ⟨n - (f.map μ).derivative.natDegree, by omega⟩
  have hres : resultant (f.map μ) ((f.map μ).derivative) m n =
      resultant (f.map μ) ((f.map μ).derivative) m ((f.map μ).derivative.natDegree) := by
    rw [hk, resultant_add_right_deg _ _ _ _ _ (le_refl _)]
    have : (f.map μ).coeff m = 1 := by
      rw [← hdeg]; exact hfm.coeff_natDegree
    rw [this, one_pow, one_mul]
  have hd : d ≠ 0 := by
    intro h0
    have : resultant (f.map μ) ((f.map μ).derivative) m n = 0 := by
      rw [derivative_map, resultant_map_map]
      change μ d = 0
      rw [h0, map_zero]
    rw [hres] at this
    have hu : IsUnit (resultant (f.map μ) (f.map μ).derivative m (f.map μ).derivative.natDegree) := by
      rw [← hdeg]; exact hunit
    rw [this] at hu
    exact not_isUnit_zero hu
  have hfq : (f.map η).natDegree = m := hf.natDegree_map η
  have hdq : (f.map η).derivative.natDegree = n := by
    rw [derivative_map]; exact natDegree_map_eq_of_injective hη _
  have hrq : resultant (f.map η) (f.map η).derivative ≠ 0 := by
    have e : resultant (f.map η) (f.map η).derivative =
        resultant (f.map η) (f.map η).derivative m n := by
      show resultant _ _ (f.map η).natDegree (f.map η).derivative.natDegree = _
      rw [hfq, hdq]
    rw [e, derivative_map, resultant_map_map]
    intro h
    exact hd (hη (by simpa using h))
  have hnz : f.map η ≠ 0 := (hf.map η).ne_zero
  have : ¬ ¬ IsCoprime (f.map η) (f.map η).derivative := by
    intro hnc
    apply hrq
    exact resultant_eq_zero_iff.mpr ⟨Or.inl hnz, hnc⟩
  exact not_not.mp this

end CatalanCore.GNV
