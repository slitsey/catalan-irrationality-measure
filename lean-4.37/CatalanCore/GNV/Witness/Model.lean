module

public import CatalanCore.GNV.GSeedModel
public import CatalanCore.GNV.Witness.Scale
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace CatalanCore.GNV.Witness

open Polynomial CatalanCore.Krisman.PrimeDilation.Carry CatalanMeasure.Parametric

/-- A `p`-integral rational has denominator prime to `p`. -/
theorem not_dvd_den_of_mem_Zl {p : ℕ} [Fact p.Prime] {x : ℚ} (h : x ∈ Zl p) :
    ¬ (p : ℤ) ∣ (x.den : ℤ) := by
  intro hd
  have hp : p.Prime := Fact.out
  have hd' : p ∣ x.den := by exact_mod_cast hd
  by_cases hx : x = 0
  · subst hx
    rw [Rat.den_zero] at hd'
    exact hp.one_lt.ne' (Nat.dvd_one.mp hd')
  have hn : ¬ p ∣ x.num.natAbs := by
    intro h1
    have := Nat.dvd_gcd h1 hd'
    rw [x.reduced] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hn' : ¬ (p : ℤ) ∣ x.num := fun h1 => hn (Int.natCast_dvd.mp h1)
  have h1 : padicNorm p (x.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hn'
  have h2 : padicNorm p (x.den : ℚ) < 1 := by
    refine lt_of_le_of_ne (padicNorm.of_nat _) ?_
    intro h3
    exact ((padicNorm.nat_eq_one_iff _).mp h3) hd'
  have h3 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have h4 : padicNorm p (x.num : ℚ) = padicNorm p x * padicNorm p (x.den : ℚ) := by
    rw [h3, padicNorm.mul]
  have hxle : padicNorm p x ≤ 1 := h
  have h5 : 0 ≤ padicNorm p (x.den : ℚ) := padicNorm.nonneg _
  have h6 : padicNorm p x * padicNorm p (x.den : ℚ) ≤ 1 * padicNorm p (x.den : ℚ) :=
    mul_le_mul_of_nonneg_right hxle h5
  linarith

theorem padicNorm_eq_one_of_num_den {p : ℕ} [Fact p.Prime] {r : ℚ} (hnum : ¬ (p : ℤ) ∣ r.num)
    (hden : ¬ (p : ℤ) ∣ (r.den : ℤ)) : padicNorm p r = 1 := by
  have e : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  have h1 : padicNorm p (r.num : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
  have h2 : padicNorm p (r.den : ℚ) = 1 :=
    (padicNorm.nat_eq_one_iff _).mpr (fun h => hden (by exact_mod_cast h))
  conv_lhs => rw [e]
  rw [padicNorm.div, h1, h2, div_one]

/-- The monic normalisation of a `p`-adically integral seed with unit leading coefficient has
`p`-integral coefficients. -/
theorem gSeed_normalised_coeff_mem_Zl {P : Parameters} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hH : P.H 1 ≤ p) (σ : ℤ)
    (hnum : ¬ (p : ℤ) ∣ (gSeed P σ).leadingCoeff.num)
    (hden : ¬ (p : ℤ) ∣ ((gSeed P σ).leadingCoeff.den : ℤ)) (k : ℕ) :
    ((gSeed P σ * C (gSeed P σ).leadingCoeff⁻¹).coeff k) ∈ Zl p := by
  rw [coeff_mul_C]
  refine mul_mem ?_ (inv_mem_Zl (padicNorm_eq_one_of_num_den hnum hden))
  have h := congrArg (fun q => q.coeff k) (seedZp_map_padic (P := P) (p := p) hp2 hH σ)
  simp only [coeff_map] at h
  rw [mem_Zl]
  have h1 : ‖(algebraMap ℚ ℚ_[p] ((gSeed P σ).coeff k))‖ ≤ 1 := by
    rw [← h]
    exact PadicInt.norm_le_one _
  have h2 : ‖(algebraMap ℚ ℚ_[p] ((gSeed P σ).coeff k))‖ = padicNorm p ((gSeed P σ).coeff k) :=
    Padic.eq_padicNorm _
  rw [h2] at h1
  exact_mod_cast h1

/-- ONE integer `m` prime to `p`, common to the three normalised seeds, gives monic integral
models `g i` of `(f i * C lc⁻¹).scaleRoots m`. -/
theorem exists_common_unit_model {p : ℕ} [Fact p.Prime] (f : Fin 3 → ℚ[X]) (hf : ∀ i, f i ≠ 0)
    (hint : ∀ i k, (f i * C (f i).leadingCoeff⁻¹).coeff k ∈ Zl p) :
    ∃ (m : ℤ) (g : Fin 3 → ℤ[X]), ¬ (p : ℤ) ∣ m ∧ (∀ i, (g i).Monic) ∧
      (∀ i, (g i).natDegree = (f i).natDegree) ∧
      ∀ i, (g i).map (Int.castRingHom ℚ) = (f i * C (f i).leadingCoeff⁻¹).scaleRoots (m : ℚ) := by
  set N : Fin 3 → ℚ[X] := fun i => f i * C (f i).leadingCoeff⁻¹ with hN
  have hmon : ∀ i, (N i).Monic := fun i => monic_mul_leadingCoeff_inv (hf i)
  have hdegN : ∀ i, (N i).natDegree = (f i).natDegree := fun i =>
    natDegree_mul_C_of_isUnit
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hf i)))) (f i)
  let D : ℕ := ∏ i, ∏ k ∈ Finset.range ((N i).natDegree + 1), ((N i).coeff k).den
  have hD : ¬ (p : ℤ) ∣ (D : ℤ) := by
    have hpr : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    intro hd
    have hd' : (p : ℤ) ∣ ∏ i, ∏ k ∈ Finset.range ((N i).natDegree + 1), (((N i).coeff k).den : ℤ) := by
      simpa [D] using hd
    obtain ⟨i, -, hi⟩ := (_root_.Prime.dvd_finsetProd_iff hpr _).mp hd'
    obtain ⟨k, -, hk⟩ := (_root_.Prime.dvd_finsetProd_iff hpr _).mp hi
    exact not_dvd_den_of_mem_Zl (hint i k) hk
  have hz : ∀ i k, k ≤ (N i).natDegree → ∃ z : ℤ, (D : ℚ) * (N i).coeff k = z := by
    intro i k hk
    have hdv : ((N i).coeff k).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun k => ((N i).coeff k).den)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ k ∈ Finset.range ((N i).natDegree + 1),
          ((N i).coeff k).den) (Finset.mem_univ i))
    obtain ⟨t, ht⟩ := hdv
    refine ⟨t * ((N i).coeff k).num, ?_⟩
    have := Rat.mul_den_eq_num ((N i).coeff k)
    rw [ht]
    push_cast
    linear_combination (t : ℚ) * this
  have hl : ∀ i, (N i).scaleRoots (algebraMap ℤ ℚ (D : ℤ)) ∈ Polynomial.lifts (algebraMap ℤ ℚ) := by
    intro i
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    by_cases hn : n ≤ (N i).natDegree
    · obtain ⟨e, he⟩ : ∃ e, (N i).natDegree - n = e := ⟨_, rfl⟩
      rw [he]
      cases e with
      | zero =>
        have : n = (N i).natDegree := by omega
        subst this
        refine ⟨1, ?_⟩
        have := (hmon i).coeff_natDegree
        simp [this]
      | succ e =>
        obtain ⟨z, hzz⟩ := hz i n hn
        refine ⟨(D : ℤ) ^ e * z, ?_⟩
        simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
        rw [← hzz]
        ring
    · have : (N i).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this, zero_mul]
      exact ⟨0, by simp⟩
  have hex : ∀ i, ∃ g : ℤ[X], g.map (algebraMap ℤ ℚ) = (N i).scaleRoots (algebraMap ℤ ℚ (D : ℤ)) ∧
      g.natDegree = ((N i).scaleRoots (algebraMap ℤ ℚ (D : ℤ))).natDegree ∧ g.Monic := fun i =>
    lifts_and_natDegree_eq_and_monic (hl i) ((monic_scaleRoots_iff _).2 (hmon i))
  choose g hmap hdeg hmonic using hex
  refine ⟨(D : ℤ), g, hD, hmonic, fun i => ?_, fun i => ?_⟩
  · rw [hdeg i, natDegree_scaleRoots, hdegN i]
  · have := hmap i
    simpa using this

theorem model_mod_eq {ℓ : ℕ} [Fact ℓ.Prime] {R G : (ZMod ℓ)[X]} {c u : ZMod ℓ} (hc : c ≠ 0)
    (hu : u ≠ 0) (h : R = C c * G.comp (C u * X)) : G = C c⁻¹ * scaleX u⁻¹ R := by
  rw [h]
  unfold scaleX
  rw [mul_comp, C_comp, comp_assoc]
  have : (C u * X : (ZMod ℓ)[X]).comp (C u⁻¹ * X) = X := by
    simp only [mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  rw [this, comp_X, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]

theorem bezout_deriv_C_mul {ℓ : ℕ} [Fact ℓ.Prime] {k : ZMod ℓ} (hk : k ≠ 0) {F : (ZMod ℓ)[X]}
    (h : ∃ a b : (ZMod ℓ)[X], a * F + b * F.derivative = 1) :
    ∃ a b : (ZMod ℓ)[X], a * (C k * F) + b * (C k * F).derivative = 1 := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨C k⁻¹ * a, C k⁻¹ * b, ?_⟩
  rw [derivative_C_mul]
  calc C k⁻¹ * a * (C k * F) + C k⁻¹ * b * (C k * F.derivative)
      = (C k⁻¹ * C k) * (a * F + b * F.derivative) := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hk, C_1, one_mul, h]

theorem bezout_frob_C_mul {ℓ : ℕ} [Fact ℓ.Prime] {k : ZMod ℓ} (hk : k ≠ 0) {F : (ZMod ℓ)[X]}
    (h : ∃ c d : (ZMod ℓ)[X], c * F + d * (X ^ ℓ - X) = 1) :
    ∃ c d : (ZMod ℓ)[X], c * (C k * F) + d * (X ^ ℓ - X) = 1 := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨C k⁻¹ * a, b, ?_⟩
  calc C k⁻¹ * a * (C k * F) + b * (X ^ ℓ - X)
      = (C k⁻¹ * C k) * (a * F) + b * (X ^ ℓ - X) := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hk, C_1, one_mul, h]

end CatalanCore.GNV.Witness
