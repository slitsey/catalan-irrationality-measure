module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Row L3, the rank of a jet functional (spec A2, [F1] Props 3.2 and 3.3)

A functional on polynomials that reads only the Taylor coefficients of order `≤ M x` at finitely many
points `pt x` has a Hankel matrix `H r s = λ (X^(r+s))` of rank `≤ Σ_x (M x + 1)`: every minor of larger
size vanishes.  This is the rank bound for the alive part of a class form (the jet at the pole: Prop 3.2;
the jets at the window points: Prop 3.3).  The proof factors `H = Yᵀ A Y` through the jet space
(the Taylor coefficients of a product are the convolution of those of the factors) and bounds the rank.
-/

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix Finset Polynomial

section

variable {K : Type*} [Field K]

/-- A square matrix factoring through an index type of smaller cardinality has vanishing minors of the
larger size. -/
lemma det_submatrix_eq_zero_of_factor {h : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin h) (Fin h) K) (Y : Matrix ι (Fin h) K) (A : Matrix ι ι K)
    (hH : H = Yᵀ * A * Y) (j : ℕ) (hj : Fintype.card ι < j) (f g : Fin j → Fin h) :
    (H.submatrix f g).det = 0 := by
  classical
  by_contra hd
  have hH' : H.submatrix f g = (Yᵀ * A).submatrix f id * Y.submatrix id g := by
    rw [hH, Matrix.submatrix_mul (Yᵀ * A) Y f id g Function.bijective_id]
  have hu : IsUnit (H.submatrix f g) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 : (H.submatrix f g).rank ≤ Fintype.card ι := by
    rw [hH']
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  simp only [Fintype.card_fin] at h1
  omega

/-- The antidiagonal reindexing. -/
lemma sum_antidiagonal_range_eq {M : ℕ} (G : ℕ → ℕ → K) :
    ∑ m ∈ Finset.range (M + 1), ∑ p ∈ Finset.antidiagonal m, G p.1 p.2
      = ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), if k + l ≤ M then G k l else 0 := by
  classical
  rw [Finset.sum_sigma' (Finset.range (M + 1)) (fun m => Finset.antidiagonal m) (fun m p => G p.1 p.2)]
  rw [← Finset.sum_product' (Finset.range (M + 1)) (Finset.range (M + 1)) (fun k l => if k + l ≤ M then G k l else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (x.2.1, x.2.2)) (fun y => ⟨y.1 + y.2, (y.1, y.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, k, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨k, l⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨by omega, trivial⟩
  · rintro ⟨m, k, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hx.2, trivial⟩
  · rintro ⟨k, l⟩ _; rfl
  · rintro ⟨m, k, l⟩ _; rfl

/-- The jet matrix: row `(x, k)`, column `r`: the Taylor coefficient of order `k` of `X^r` at `pt x`. -/
noncomputable def jetY {σ : Type*} (pt : σ → K) (M : σ → ℕ) (h : ℕ) :
    Matrix (Σ x : σ, Fin (M x + 1)) (Fin h) K :=
  fun i r => (taylor (pt i.1) ((X : K[X]) ^ (r : ℕ))).coeff (i.2 : ℕ)

/-- The block-diagonal middle matrix `A (x, k) (x', l) = [x = x'] α x (k + l)` (zero if `k + l > M x`). -/
def jetA {σ : Type*} [DecidableEq σ] (M : σ → ℕ) (α : σ → ℕ → K) :
    Matrix (Σ x : σ, Fin (M x + 1)) (Σ x : σ, Fin (M x + 1)) K :=
  fun i i' => if i.1 = i'.1 ∧ (i.2 : ℕ) + (i'.2 : ℕ) ≤ M i.1 then α i.1 ((i.2 : ℕ) + (i'.2 : ℕ)) else 0

/-- **The rank bound for a jet functional.**  If `H r s = Σ_x Σ_{m ≤ M x} α x m · [w^m] (X^(r+s))(pt x + w)`,
every `j × j` minor of `H` with `j > Σ_x (M x + 1)` vanishes. -/
theorem hankel_jets_minor_zero {h : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (pt : σ → K)
    (M : σ → ℕ) (α : σ → ℕ → K) (H : Matrix (Fin h) (Fin h) K)
    (hH : ∀ r s : Fin h, H r s = ∑ x, ∑ m ∈ Finset.range (M x + 1),
      α x m * ((taylor (pt x) ((X : K[X]) ^ ((r : ℕ) + (s : ℕ)))).coeff m))
    (j : ℕ) (hj : ∑ x, (M x + 1) < j) (f g : Fin j → Fin h) :
    (H.submatrix f g).det = 0 := by
  classical
  have hcard : Fintype.card (Σ x : σ, Fin (M x + 1)) = ∑ x, (M x + 1) := by
    simp [Fintype.card_sigma]
  refine det_submatrix_eq_zero_of_factor H (jetY pt M h) (jetA M α) ?_ j
    (by rw [hcard]; exact hj) f g
  ext r s
  rw [hH]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma, jetY, jetA]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : ∀ l : Fin (M x + 1), (∑ x2 : σ, ∑ x3 : Fin (M x2 + 1),
      ((taylor (pt x2)) (X ^ (r : ℕ))).coeff (x3 : ℕ) *
        (if x2 = x ∧ (x3 : ℕ) + (l : ℕ) ≤ M x2 then α x2 ((x3 : ℕ) + (l : ℕ)) else 0))
      = ∑ k : Fin (M x + 1), ((taylor (pt x)) (X ^ (r : ℕ))).coeff (k : ℕ) *
        (if (k : ℕ) + (l : ℕ) ≤ M x then α x ((k : ℕ) + (l : ℕ)) else 0) := by
    intro l
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [e1]
  have hprod : ∀ m, (taylor (pt x) ((X : K[X]) ^ ((r : ℕ) + (s : ℕ)))).coeff m
      = ∑ p ∈ Finset.antidiagonal m,
          (taylor (pt x) ((X : K[X]) ^ (r : ℕ))).coeff p.1 *
            (taylor (pt x) ((X : K[X]) ^ (s : ℕ))).coeff p.2 := by
    intro m
    rw [pow_add, taylor_mul, Polynomial.coeff_mul]
  have hL : ∑ m ∈ Finset.range (M x + 1), α x m *
        ((taylor (pt x)) (X ^ ((r : ℕ) + (s : ℕ)))).coeff m
      = ∑ m ∈ Finset.range (M x + 1), ∑ p ∈ Finset.antidiagonal m,
          α x (p.1 + p.2) * (((taylor (pt x)) (X ^ (r : ℕ))).coeff p.1 *
            ((taylor (pt x)) (X ^ (s : ℕ))).coeff p.2) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_antidiagonal.mp hp]
  rw [hL, sum_antidiagonal_range_eq (fun k l => α x (k + l) *
    (((taylor (pt x)) (X ^ (r : ℕ))).coeff k * ((taylor (pt x)) (X ^ (s : ℕ))).coeff l))]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range (M x + 1), if k + l ≤ M x then
    α x (k + l) * (((taylor (pt x)) (X ^ (r : ℕ))).coeff k *
      ((taylor (pt x)) (X ^ (s : ℕ))).coeff l) else 0)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun l => if (k : ℕ) + l ≤ M x then
    α x ((k : ℕ) + l) * (((taylor (pt x)) (X ^ (r : ℕ))).coeff k *
      ((taylor (pt x)) (X ^ (s : ℕ))).coeff l) else 0)]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

end

end CatalanCore.Uniform.Content.Generic.UR
