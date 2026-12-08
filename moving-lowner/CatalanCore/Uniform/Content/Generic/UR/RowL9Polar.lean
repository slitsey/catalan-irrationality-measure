module

public import CatalanCore.Uniform.Content.Generic.UR.RowL9
public import CatalanCore.Uniform.Content.Generic.HOL.Umbral

@[expose] public section

/-!
# L9 (C37), the sharp polar row: `r_p` slots at `−1` for the umbral moments

[PC] Lemma B / Corollary P4.  For a prime `p > J + 1` (so `J!` is a unit), von Staudt–Clausen
(`Bernoulli.vonStaudt_clausen`) gives `v(μ_e) ≥ −1` for the umbral moments
`μ(t^e) = (−1)^e B_{2e+2} ∏_{k=3}^{J+1}(2e+k)/J!`, and `v(μ_e) ≥ 0` as soon as `2(e+1) < J(p−1)`:
if `(p−1) ∤ 2e+2` then `B_{2e+2}` is `p`-integral, and if `2e+2 = k(p−1)`, `1 ≤ k < J`, the factor
`2e + (k+2) = kp` of the product cancels the pole of `B`.
`Poly(y^m R)` has degree `≤ m + deg num − deg den`, so on the reflected sector basis `(X²)^i` the rows
`i < L` of the Gram matrix of `ℒ_∞` are `p`-integral, `L = min h ⌈T/2⌉`,
`T = deg den + (J(p−1) − 2) + 2 − 2h − deg num`, and every entry has `v ≥ −1`: the rungs are
`(−1)^{h−L} ++ 0^L` (`rungRel_polar`, with `L` from `UR/RowL9.rungRel_lastRows`).  For the design
`R = D_N^{w}/D_K` (`h = K − N`), `h − L = r_p = (w)N + h − J(p−1)/2`, the count of [PC] P4 with `w = J+1`.
The moments on the reflected `y`-line are the umbral ones up to a sign `±1` (`UmbralY`) and `0` on odd
powers.
-/

namespace CatalanCore.Uniform.Content.Generic.UR
namespace L9

open Polynomial Finset
open CatalanCore.Uniform.Content.Generic.HOL (umbralMoment)

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {p : ℕ}

lemma neg_one_le_zero_wt : (-1 : WithTop ℤ) ≤ 0 := by
  first
    | exact (WithTop.coe_le_coe.2 (by norm_num : (-1 : ℤ) ≤ 0))
    | (rw [← WithTop.coe_zero, ← WithTop.coe_one, ← WithTop.coe_neg]; exact WithTop.coe_le_coe.2 (by norm_num))
    | decide
    | (show (((-1 : ℤ)) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ); exact WithTop.coe_le_coe.2 (by norm_num))

lemma charZero_of_pv (hpv : PAdicVal v p) : CharZero K := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  have := hpv.nat n (Nat.pos_of_ne_zero hn0)
  rw [hn, AddValuation.map_zero] at this
  exact absurd this (by simp)

lemma v_prime_self (hp : p.Prime) (hpv : PAdicVal v p) : v ((p : ℕ) : K) = 1 := by
  rw [hpv.nat p hp.pos, Nat.multiplicity_self hp.one_lt]
  simp

lemma v_prime_ne (hp : p.Prime) (hpv : PAdicVal v p) {q : ℕ} (hq : q.Prime) (hne : q ≠ p) :
    v ((q : ℕ) : K) = 0 := by
  rw [hpv.nat q hq.pos, multiplicity_eq_zero_of_not_dvd]
  · simp
  · intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd).symm

lemma v_inv_prime (hp : p.Prime) (hpv : PAdicVal v p) {q : ℕ} (hq : q.Prime) :
    -1 ≤ v (((1 : ℚ) / (q : ℚ) : ℚ) : K) ∧ (q ≠ p → 0 ≤ v (((1 : ℚ) / (q : ℚ) : ℚ) : K)) := by
  haveI := charZero_of_pv hpv
  have e : (((1 : ℚ) / (q : ℚ) : ℚ) : K) = ((q : ℕ) : K)⁻¹ := by push_cast; simp
  rw [e, AddValuation.map_inv]
  by_cases hqp : q = p
  · subst hqp
    rw [v_prime_self hq hpv]
    exact ⟨le_refl _, fun h => absurd rfl h⟩
  · rw [v_prime_ne hp hpv hq hqp]
    exact ⟨by rw [neg_zero]; exact neg_one_le_zero_wt, fun _ => by simp⟩

/-- **von Staudt, as valuations**: `v(B_{2m}) ≥ −1`, and `≥ 0` if `(p−1) ∤ 2m`. -/
lemma v_bernoulli (hp : p.Prime) (hpv : PAdicVal v p) (m : ℕ) :
    -1 ≤ v (((bernoulli (2 * m) : ℚ)) : K) ∧ (¬ (p - 1) ∣ 2 * m → 0 ≤ v (((bernoulli (2 * m) : ℚ)) : K)) := by
  haveI := charZero_of_pv hpv
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set F := (range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m) with hF
  have hB : (bernoulli (2 * m) : ℚ) = (z : ℚ) - ∑ q ∈ F, (1 : ℚ) / q := by
    linarith [hz]
  have hBK : (((bernoulli (2 * m) : ℚ)) : K) = (z : K) - ∑ q ∈ F, (((1 : ℚ) / (q : ℚ) : ℚ) : K) := by
    rw [hB]; push_cast; rfl
  have hz0 : 0 ≤ v (z : K) := v_int_nonneg hpv z
  have key : ∀ c : WithTop ℤ, c ≤ 0 → (∀ q ∈ F, c ≤ v (((1 : ℚ) / (q : ℚ) : ℚ) : K)) →
      c ≤ v (((bernoulli (2 * m) : ℚ)) : K) := by
    intro c hc hq
    rw [hBK, sub_eq_add_neg]
    refine AddValuation.map_le_add (v := v) (le_trans hc hz0) ?_
    rw [AddValuation.map_neg]
    exact AddValuation.map_le_sum (v := v) hq
  have hFp : ∀ q ∈ F, q.Prime := fun q hq => ((mem_filter.1 hq).2).1
  refine ⟨key (-1) neg_one_le_zero_wt fun q hq => (v_inv_prime hp hpv (hFp q hq)).1, fun hnd => ?_⟩
  refine key 0 le_rfl fun q hq => (v_inv_prime hp hpv (hFp q hq)).2 ?_
  rintro rfl
  exact hnd ((mem_filter.1 hq).2).2

lemma not_dvd_factorial_of_lt (hp : p.Prime) : ∀ {J : ℕ}, J < p → ¬ p ∣ J.factorial
  | 0, _ => by simpa using hp.not_dvd_one
  | J + 1, hJ => by
    rw [Nat.factorial_succ]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · have := Nat.le_of_dvd (Nat.succ_pos J) h1; omega
    · exact not_dvd_factorial_of_lt hp (by omega) h1

lemma v_factorial_unit (hp : p.Prime) (hpv : PAdicVal v p) {J : ℕ} (hJ : J < p) :
    v ((J.factorial : ℕ) : K) = 0 := by
  rw [hpv.nat _ (Nat.factorial_pos J), multiplicity_eq_zero_of_not_dvd]
  · simp
  · exact not_dvd_factorial_of_lt hp hJ

/-- **The valuations of the umbral moments** (p > J + 1). -/
theorem v_umbral (hp : p.Prime) (hpv : PAdicVal v p) {J : ℕ} (hJ : J + 1 < p) (e : ℕ) :
    -1 ≤ v (umbralMoment K J e) ∧
      (2 * (e + 1) < J * (p - 1) → 0 ≤ v (umbralMoment K J e)) := by
  haveI := charZero_of_pv hpv
  have hJf := v_factorial_unit hp hpv (J := J) (by omega)
  have hprod : 0 ≤ v (∏ k ∈ Finset.Icc 3 (J + 1), ((2 * e + k : ℕ) : K)) :=
    (Rv v).prod_mem (fun k _ => (show 0 ≤ v (((2 * e + k : ℕ)) : K) from v_nat_nonneg hpv _))
  have hB := v_bernoulli hp hpv (e + 1)
  have e2 : 2 * e + 2 = 2 * (e + 1) := by ring
  have hsign : v (((-1 : K)) ^ e) = 0 := by simp [AddValuation.map_pow, AddValuation.map_neg]
  have hform : v (umbralMoment K J e) = v (((bernoulli (2 * (e + 1)) : ℚ)) : K) +
      v (∏ k ∈ Finset.Icc 3 (J + 1), ((2 * e + k : ℕ) : K)) := by
    unfold umbralMoment
    rw [AddValuation.map_div, hJf, sub_zero, AddValuation.map_mul, AddValuation.map_mul, hsign, zero_add, e2]
  refine ⟨?_, fun hlt => ?_⟩
  · rw [hform]
    calc (-1 : WithTop ℤ) = -1 + 0 := by simp
      _ ≤ _ := add_le_add hB.1 hprod
  · rw [hform]
    by_cases hd : (p - 1) ∣ 2 * (e + 1)
    · obtain ⟨k', hk'⟩ := hd
      have hk1 : 1 ≤ k' := by
        rcases Nat.eq_zero_or_pos k' with h0 | h0
        · subst h0; omega
        · exact h0
      have hkJ : k' < J := by
        have : (p - 1) * k' < (p - 1) * J := by rw [hk'.symm]; rw [mul_comm J] at hlt; exact hlt
        exact Nat.lt_of_mul_lt_mul_left this
      have hmem : k' + 2 ∈ Finset.Icc 3 (J + 1) := by simp only [Finset.mem_Icc]; omega
      have hdiv : 2 * e + (k' + 2) = p * k' := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
        simp only [Nat.add_sub_cancel] at hk'
        nlinarith
      have h1 : 1 ≤ v (∏ k ∈ Finset.Icc 3 (J + 1), ((2 * e + k : ℕ) : K)) := by
        rw [← Finset.mul_prod_erase _ _ hmem, AddValuation.map_mul]
        have hr : 0 ≤ v (∏ k ∈ (Finset.Icc 3 (J + 1)).erase (k' + 2), ((2 * e + k : ℕ) : K)) :=
          (Rv v).prod_mem (fun k _ => (show 0 ≤ v (((2 * e + k : ℕ)) : K) from v_nat_nonneg hpv _))
        have hf : v (((2 * e + (k' + 2) : ℕ)) : K) = 1 + v ((k' : ℕ) : K) := by
          rw [hdiv]; push_cast
          rw [AddValuation.map_mul, v_prime_self hp hpv]
        calc (1 : WithTop ℤ) ≤ 1 + v ((k' : ℕ) : K) :=
              le_add_of_nonneg_right (v_nat_nonneg hpv _)
          _ = v (((2 * e + (k' + 2) : ℕ)) : K) := hf.symm
          _ ≤ _ := le_add_of_nonneg_right hr
      calc (0 : WithTop ℤ) = -1 + 1 := by simp
        _ ≤ _ := add_le_add hB.1 h1
    · calc (0 : WithTop ℤ) = 0 + 0 := by simp
        _ ≤ _ := add_le_add (hB.2 hd) hprod

/-- The moments on the reflected `y`-line: `0` on odd powers, `±` the umbral moment at `y^{2e}`. -/
def UmbralY (K : Type*) [Field K] (J : ℕ) (μ : ℕ → K) : Prop :=
  ∀ d, (d % 2 = 1 → μ d = 0) ∧
    (d % 2 = 0 → μ d = umbralMoment K J (d / 2) ∨ μ d = -umbralMoment K J (d / 2))

theorem v_umbralY (hp : p.Prime) (hpv : PAdicVal v p) {J : ℕ} (hJ : J + 1 < p) {μ : ℕ → K}
    (hμ : UmbralY K J μ) (d : ℕ) :
    -1 ≤ v (μ d) ∧ (d + 2 < J * (p - 1) → 0 ≤ v (μ d)) := by
  by_cases hd : d % 2 = 1
  · rw [(hμ d).1 hd, AddValuation.map_zero]
    exact ⟨le_top, fun _ => le_top⟩
  · have hd0 : d % 2 = 0 := by omega
    have hu := v_umbral hp hpv hJ (d / 2)
    have hd2 : 2 * (d / 2 + 1) = d + 2 := by omega
    rcases (hμ d).2 hd0 with h | h <;> rw [h]
    · exact ⟨hu.1, fun hl => hu.2 (by omega)⟩
    · rw [AddValuation.map_neg]
      exact ⟨hu.1, fun hl => hu.2 (by omega)⟩

/-! ### The rows -/

lemma gramSec_true (h : ℕ) (L : PolyForm K) (i j : Fin h) :
    gramSec true h L i j = L ((X : K[X]) ^ (2 * ((i : ℕ) + (j : ℕ)))) := by
  simp only [gramSec, ite_true, gramPAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, gram, Matrix.of_apply]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1; ring

/-- The first non-integral moment index: `d₀ = J(p−1) − 2`. -/
def d0 (J p : ℕ) : ℕ := J * (p - 1) - 2

/-- **Number of `p`-integral rows**: `L = min h ⌈T/2⌉`, `T = deg den + d₀ + 2 − 2h − deg num`. -/
noncomputable def polarL (conf : Conf) (J p h : ℕ) : ℕ :=
  min h ((((Conf.den (K := K) conf).natDegree : ℤ) + (d0 J p : ℤ) + 2 - 2 * (h : ℤ) -
    ((Conf.num (K := K) conf).natDegree : ℤ) + 1) / 2).toNat

theorem polarGram_entries (hp : p.Prime) (hpv : PAdicVal v p) {J : ℕ} (hJ : J + 1 < p) {μ : ℕ → K}
    (hμ : UmbralY K J μ) (conf : Conf) (h : ℕ) (i j : Fin h) :
    -1 ≤ v (gramSec true h (Lc μ ∘ₗ conf.poly) i j) ∧
      (2 * ((i : ℕ) + (h - 1)) + (Conf.num (K := K) conf).natDegree <
          (Conf.den (K := K) conf).natDegree + d0 J p →
        0 ≤ v (gramSec true h (Lc μ ∘ₗ conf.poly) i j)) := by
  have hj := j.2
  rw [gramSec_true]
  simp only [LinearMap.comp_apply]
  set m := 2 * ((i : ℕ) + (j : ℕ)) with hm
  have hQ := intPoly_poly hpv conf (intPoly_X_pow (K := K) (v := v) m)
  refine ⟨?_, fun hcond => ?_⟩
  · refine le_trans (Finset.le_inf fun d _ => (v_umbralY hp hpv hJ hμ d).1) (lc_val_ge μ hQ le_rfl)
  · by_cases hlt : ((X : K[X]) ^ m * Conf.num (K := K) conf).natDegree <
        (Conf.den (K := K) conf).natDegree
    · have h0 : conf.poly ((X : K[X]) ^ m) = 0 := by
        rw [Conf.poly_apply]
        exact (divByMonic_eq_zero_iff conf.den_monic).2 (degree_lt_degree hlt)
      rw [h0, map_zero, AddValuation.map_zero]; exact le_top
    · have hle : (Conf.den (K := K) conf).natDegree ≤ m + (Conf.num (K := K) conf).natDegree := by
        have := natDegree_mul_le (p := (X : K[X]) ^ m) (q := Conf.num (K := K) conf)
        rw [natDegree_X_pow] at this
        omega
      have hdeg : (conf.poly ((X : K[X]) ^ m)).natDegree <
          d0 J p := by
        rw [Conf.poly_apply, natDegree_divByMonic _ conf.den_monic]
        have := natDegree_mul_le (p := (X : K[X]) ^ m) (q := Conf.num (K := K) conf)
        rw [natDegree_X_pow] at this
        omega
      refine le_trans (Finset.le_inf fun d hd => ?_) (lc_val_ge μ hQ le_rfl)
      have hd' : d ≤ (conf.poly ((X : K[X]) ^ m)).natDegree := by
        have := mem_range.1 hd; omega
      refine (v_umbralY hp hpv hJ hμ d).2 ?_
      unfold d0 at hdeg
      omega

/-- **The sharp polar row.**  On the reflected sector basis, the Gram matrix of the umbral `ℒ_∞` has the rung
relation with `h − L` rungs at `−1` and `L` at `0`. -/
theorem rungRel_polar (hp : p.Prime) (hpv : PAdicVal v p) {J : ℕ} (hJ : J + 1 < p) {μ : ℕ → K}
    (hμ : UmbralY K J μ) (conf : Conf) (h : ℕ) :
    RungRel v (List.replicate (h - polarL (K := K) conf J p h) (-1 : ℤ) ++
        List.replicate (polarL (K := K) conf J p h) 0) (gramSec true h (Lc μ ∘ₗ conf.poly)) := by
  have hL : polarL (K := K) conf J p h ≤ h := min_le_left _ _
  have key := rungRel_lastRows (v := v) (h - polarL (K := K) conf J p h) (Nat.sub_le _ _)
    (gramSec true h (Lc μ ∘ₗ conf.poly))
    (fun i c hi => by
      refine (polarGram_entries hp hpv hJ hμ conf h i c).2 ?_
      have hi' : (i : ℕ) < polarL (K := K) conf J p h := by omega
      unfold polarL at hi'
      have := i.2
      omega)
    (fun i c => (polarGram_entries hp hpv hJ hμ conf h i c).1)
  have e : h - (h - polarL (K := K) conf J p h) = polarL (K := K) conf J p h := by omega
  rwa [e] at key

end L9

end CatalanCore.Uniform.Content.Generic.UR
