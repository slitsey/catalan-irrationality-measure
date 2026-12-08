module

public import CatalanCore.Uniform.Content.Generic.UR.RowL3Rank

@[expose] public section


/-!
# Row L3, reflected spine: the rank of a jet functional on even powers (spec §3.3, [F1] Props 3.2, 3.3)

For a reflected family the test functions are `X^(2(r+s))`.  A functional reading `x`-jets of order `≤ M`
at a point `a` of `X^(2t)` reads `y`-jets of order `≤ M` at `a²` of `X^t` (`sq_jet_reduce`: the Taylor
expansion of `X^(2t)` at `a` is that of `X^t` at `a²` composed with `x² + 2a x`, a polynomial of order
`≥ 1`).  The Gram matrix on the even powers therefore has the rank bound of `hankel_jets_minor_zero`, and
the jets at the mirror points `a` and `−a` (same `a²`) are counted once.
-/
namespace CatalanCore.Uniform.Content.Generic.UR

open Polynomial

section SqJets

variable {K : Type*} [Field K]

/-- The coefficient of a composition with a polynomial of order `≥ 1`: only `k ≤ m` contributes. -/
lemma coeff_comp_trunc (P Q : K[X]) (hQ : (X : K[X]) ∣ Q) (m : ℕ) :
    (P.comp Q).coeff m = ∑ k ∈ Finset.range (m + 1), P.coeff k * (Q ^ k).coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | monomial n c =>
    rw [monomial_comp, coeff_C_mul]
    have e : ∀ k, (monomial n c).coeff k * (Q ^ k).coeff m =
        if n = k then c * (Q ^ k).coeff m else 0 := by
      intro k
      rw [coeff_monomial, Finsupp.single_apply]
      split_ifs <;> simp
    simp only [e]
    rw [Finset.sum_ite_eq]
    by_cases hn : n < m + 1
    · rw [if_pos (by simpa using hn)]
    · rw [if_neg (by simpa using hn)]
      obtain ⟨R, rfl⟩ := hQ
      rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero]

/-- The Taylor expansion at `a` of an even power is the Taylor expansion at `a²` composed with `x² + 2a x`. -/
lemma taylor_even_pow (a : K) (t : ℕ) :
    taylor a ((X : K[X]) ^ (2 * t)) =
      (taylor (a ^ 2) ((X : K[X]) ^ t)).comp (X ^ 2 + C (2 * a) * X) := by
  rw [taylor_apply, taylor_apply, pow_comp, X_comp, pow_comp, X_comp, pow_comp, add_comp, X_comp,
    C_comp, pow_mul]
  congr 1
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- The weight of the `k`-th `y`-jet at `a²` induced by the weights `α` of the `x`-jets at `a`. -/
noncomputable def sqWeight (a : K) (M : ℕ) (α : ℕ → K) (k : ℕ) : K :=
  ∑ m ∈ Finset.range (M + 1), α m * ((X ^ 2 + C (2 * a) * X : K[X]) ^ k).coeff m

lemma dvd_sq_quad (a : K) : (X : K[X]) ∣ X ^ 2 + C (2 * a) * X :=
  ⟨X + C (2 * a), by ring⟩

lemma coeff_quad_pow_eq_zero (a : K) {k m : ℕ} (hkm : m < k) :
    ((X ^ 2 + C (2 * a) * X : K[X]) ^ k).coeff m = 0 := by
  obtain ⟨R, hR⟩ := dvd_sq_quad a
  rw [hR, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

/-- **The `x`-jets of an even power are `y`-jets**: a functional reading the `x`-jets of order `≤ M` at `a`
of `X^(2t)` reads the `y`-jets of order `≤ M` at `a²` of `X^t`. -/
lemma sq_jet_reduce (a : K) (M : ℕ) (α : ℕ → K) (t : ℕ) :
    ∑ m ∈ Finset.range (M + 1), α m * (taylor a ((X : K[X]) ^ (2 * t))).coeff m =
      ∑ k ∈ Finset.range (M + 1), sqWeight a M α k * (taylor (a ^ 2) ((X : K[X]) ^ t)).coeff k := by
  simp only [sqWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [taylor_even_pow, coeff_comp_trunc _ _ (dvd_sq_quad a), Finset.mul_sum]
  have hm' := Finset.mem_range.mp hm
  have hsub : Finset.range (m + 1) ⊆ Finset.range (M + 1) := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro k hk hk'
    have : m < k := by simpa using hk'
    rw [coeff_quad_pow_eq_zero a this]
    ring

/-- **Rank bound for a jet functional on even powers**: a functional reading `x`-jets of order `≤ M x` at
the points `pt x` has a Gram matrix on the even powers `X^(2(r+s))` of rank `≤ Σ_x (M x + 1)`. -/
theorem hankel_sq_minor_zero {h : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (pt : σ → K)
    (M : σ → ℕ) (α : σ → ℕ → K) (H : Matrix (Fin h) (Fin h) K)
    (hH : ∀ r s : Fin h, H r s = ∑ x, ∑ m ∈ Finset.range (M x + 1),
      α x m * ((taylor (pt x) ((X : K[X]) ^ (2 * ((r : ℕ) + (s : ℕ))))).coeff m))
    (j : ℕ) (hj : ∑ x, (M x + 1) < j) (f g : Fin j → Fin h) :
    (H.submatrix f g).det = 0 :=
  hankel_jets_minor_zero (fun x => pt x ^ 2) M (fun x k => sqWeight (pt x) (M x) (α x) k) H
    (fun r s => by
      rw [hH]
      exact Finset.sum_congr rfl fun x _ => sq_jet_reduce _ _ _ _) j hj f g

/-- **The mirror pair**: the `x`-jets of order `≤ d` at `a` and at `b = −a` read the same `y`-jets at
`a² = b²`, so the rank is `≤ d + 1`, not `2 (d + 1)`. -/
theorem hankel_sq_pair_minor_zero {h : ℕ} (a b : K) (hab : a ^ 2 = b ^ 2) (d : ℕ) (α β : ℕ → K)
    (H : Matrix (Fin h) (Fin h) K)
    (hH : ∀ r s : Fin h, H r s =
      ∑ m ∈ Finset.range (d + 1), α m * ((taylor a ((X : K[X]) ^ (2 * ((r : ℕ) + (s : ℕ))))).coeff m)
      + ∑ m ∈ Finset.range (d + 1), β m * ((taylor b ((X : K[X]) ^ (2 * ((r : ℕ) + (s : ℕ))))).coeff m))
    (j : ℕ) (hj : d + 1 < j) (f g : Fin j → Fin h) :
    (H.submatrix f g).det = 0 := by
  refine hankel_jets_minor_zero (σ := Unit) (fun _ => a ^ 2) (fun _ => d)
    (fun _ k => sqWeight a d α k + sqWeight b d β k) H ?_ j (by simpa using hj) f g
  intro r s
  simp only [Fintype.sum_unique]
  rw [hH, sq_jet_reduce, sq_jet_reduce, ← hab]
  simp only [add_mul, Finset.sum_add_distrib]

end SqJets

end CatalanCore.Uniform.Content.Generic.UR
