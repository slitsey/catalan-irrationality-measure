module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# The Cauchy/Löwner frame: data and the Löwner matrix (ledger entry C07; HOL(a), kind C5)

Spec `CONTENT-CLASSFORM-SPEC` §1.3 ("Cauchy / Löwner frame"; [BCF] §0, [F2] Definition 1.1, 1.2).

* **Rational data** `RatData`: `r(z) = Σ_{j,m} c_{j,m} (z + s_j)^{-m} + q(z)`, the shifts `s_j = a_j/q_j`,
  the orders `m`, the coefficients `c_{j,m}` and a polynomial part `q` ([F2] Def 1.2).  Over a field `K`
  (for the Gauss ring `ℚ[x]` take `K = ℚ(x)`: the identities are formal in the free constant `x`).
* **Partial sums and diagonal**: `f_t = Σ_{k<t} r(k)` and the natural diagonal
  `d_t = x ι_t − e₀ + Σ_{k<t} r'(k)` ([F2] Def 1.2; the spec's `x ι_t + Σ r'` is `e₀ = 0`).
* **A frame** `CauchyFrame`: finite node *sets* `R = {xs r}`, `C = {ys s}` (injective enumerations), a node
  function `f` and a diagonal `d` ([F2] Def 1.1).
* **The Löwner matrix** `Φ[t, t'] = (f_{t'} − f_t)/(t' − t)` (`t ≠ t'`), `Φ[t, t] = d_t`.

All statements are for the whole parameter space (no hypothesis on the data).  The paper's standing
hypothesis `s_j ∈ ℚ ∖ ℤ_{≤ 0}` only guarantees that no `k + s_j` vanishes at a node `k ≥ 0`; in Lean the
junk value `0⁻¹ = 0` makes every statement here true without it.
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

/-- One term `c (z + s)^{-m}` of the rational data. -/
structure RatTerm (K : Type*) where
  /-- the shift `s_j = a_j / q_j` -/
  shift : K
  /-- the pole order `m` -/
  ord : ℕ
  /-- the coefficient `c_{j,m}` -/
  coeff : K

/-- **Rational data** `r(z) = Σ c (z + s)^{-m} + q(z)` ([F2] Def 1.2). -/
structure RatData (K : Type*) [Field K] where
  terms : List (RatTerm K)
  q : K[X] := 0

section Data

variable {K : Type*} [Field K]

/-- `r(z) = Σ_{j,m} c_{j,m} (z + s_j)^{-m} + q(z)`. -/
def RatData.r (D : RatData K) (z : K) : K :=
  (D.terms.map fun t => t.coeff * ((z + t.shift) ^ t.ord)⁻¹).sum + D.q.eval z

/-- `r'(z) = −Σ m c_{j,m} (z + s_j)^{-m-1} + q'(z)`. -/
def RatData.dr (D : RatData K) (z : K) : K :=
  (D.terms.map fun t => -((t.ord : K) * t.coeff) * ((z + t.shift) ^ (t.ord + 1))⁻¹).sum +
    (derivative D.q).eval z

/-- The node function `f_t = Σ_{k<t} r(k)` ([F2] Def 1.2). -/
def RatData.f (D : RatData K) (t : ℕ) : K := ∑ k ∈ Finset.range t, D.r (k : K)

/-- `Σ_{k<t} r'(k)`. -/
def RatData.dsum (D : RatData K) (t : ℕ) : K := ∑ k ∈ Finset.range t, D.dr (k : K)

/-- The natural diagonal `d_t = x ι_t − e₀ + Σ_{k<t} r'(k)` ([F2] Def 1.2; `e₀ = 0` is the spec's form).
`x` is the free (Gauss) constant, `ι_t` the diagonal weight. -/
def RatData.diag (D : RatData K) (x e₀ : K) (ι : ℕ → K) (t : ℕ) : K := x * ι t - e₀ + D.dsum t

theorem RatData.f_zero (D : RatData K) : D.f 0 = 0 := by simp [RatData.f]

theorem RatData.f_succ (D : RatData K) (t : ℕ) : D.f (t + 1) = D.f t + D.r (t : K) := by
  simp [RatData.f, Finset.sum_range_succ]

theorem RatData.dsum_succ (D : RatData K) (t : ℕ) : D.dsum (t + 1) = D.dsum t + D.dr (t : K) := by
  simp [RatData.dsum, Finset.sum_range_succ]

/-- The telescoping identity `f_{t+1} − f_t = r(t)`. -/
theorem RatData.f_succ_sub (D : RatData K) (t : ℕ) : D.f (t + 1) - D.f t = D.r (t : K) := by
  rw [D.f_succ]; ring

end Data

/-! ### Frames -/

/-- **A Cauchy frame** ([F2] Def 1.1): finite node sets `R = {xs r}`, `C = {ys s}` (injective
enumerations, so `R`, `C` are *sets*), a node function `f` and a diagonal `d` (read only on `R ∩ C`). -/
structure CauchyFrame (K : Type*) where
  n : ℕ
  xs : Fin n → ℤ
  ys : Fin n → ℤ
  hxs : Function.Injective xs
  hys : Function.Injective ys
  f : ℤ → K
  d : ℤ → K

namespace CauchyFrame

variable {K : Type*} [Field K]

/-- The row node set `R`. -/
def R (F : CauchyFrame K) : Finset ℤ := Finset.univ.image F.xs

/-- The column node set `C`. -/
def C (F : CauchyFrame K) : Finset ℤ := Finset.univ.image F.ys

/-- All nodes `R ∪ C`. -/
def nodes (F : CauchyFrame K) : Finset ℤ := F.R ∪ F.C

omit [Field K] in
theorem xs_mem_nodes (F : CauchyFrame K) (r : Fin F.n) : F.xs r ∈ F.nodes := by
  simp [nodes, R]

omit [Field K] in
theorem ys_mem_nodes (F : CauchyFrame K) (s : Fin F.n) : F.ys s ∈ F.nodes := by
  simp [nodes, C]

/-- **The Löwner (Cauchy) matrix of the frame**: `Φ[t, t'] = (f_{t'} − f_t)/(t' − t)` for `t ≠ t'`,
`Φ[t, t] = d_t` ([F2] Def 1.1). -/
def lowner (F : CauchyFrame K) : Matrix (Fin F.n) (Fin F.n) K :=
  Matrix.of fun r s =>
    if F.xs r = F.ys s then F.d (F.xs r)
    else (((F.ys s - F.xs r : ℤ) : K))⁻¹ * (F.f (F.ys s) - F.f (F.xs r))

theorem lowner_apply_diag (F : CauchyFrame K) (r s : Fin F.n) (h : F.xs r = F.ys s) :
    F.lowner r s = F.d (F.xs r) := by
  simp [lowner, h]

theorem lowner_apply_ne (F : CauchyFrame K) (r s : Fin F.n) (h : F.xs r ≠ F.ys s) :
    F.lowner r s = (((F.ys s - F.xs r : ℤ) : K))⁻¹ * (F.f (F.ys s) - F.f (F.xs r)) := by
  simp [lowner, h]

/-- **The displacement identity** `(t' − t) Φ[t, t'] = f_{t'} − f_t` off the diagonal (the only property of
`f` used by [F2] Lemma Δ and Proposition 3.1). -/
theorem displacement [CharZero K] (F : CauchyFrame K) (r s : Fin F.n) (h : F.xs r ≠ F.ys s) :
    (((F.ys s - F.xs r : ℤ) : K)) * F.lowner r s = F.f (F.ys s) - F.f (F.xs r) := by
  have hne : ((F.ys s - F.xs r : ℤ) : K) ≠ 0 := by
    have : F.ys s - F.xs r ≠ 0 := fun h0 => h (by omega)
    exact_mod_cast this
  rw [lowner_apply_ne F r s h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- The frame with the node function shifted by a constant: the Löwner matrix is unchanged
(`Λ^nd(F)` only sees `f` up to a constant, [F2] Lemma 2.3). -/
def shiftF (F : CauchyFrame K) (c : K) : CauchyFrame K :=
  { F with f := fun t => F.f t + c }

theorem lowner_shiftF (F : CauchyFrame K) (c : K) : (F.shiftF c).lowner = F.lowner := by
  ext r s
  simp [lowner, shiftF]
  rfl

/-- **The frame of rational data** ([F2] Def 1.2): nodes `xs`, `ys` (integers, read at `t.toNat`),
`f_t = Σ_{k<t} r(k)`, natural diagonal `d_t = x ι_t − e₀ + Σ_{k<t} r'(k)`. -/
def ofRat (D : RatData K) (x e₀ : K) (ι : ℕ → K) {n : ℕ} (xs ys : Fin n → ℤ)
    (hxs : Function.Injective xs) (hys : Function.Injective ys) : CauchyFrame K where
  n := n
  xs := xs
  ys := ys
  hxs := hxs
  hys := hys
  f := fun t => D.f t.toNat
  d := fun t => D.diag x e₀ ι t.toNat

theorem ofRat_f (D : RatData K) (x e₀ : K) (ι : ℕ → K) {n : ℕ} (xs ys : Fin n → ℤ)
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (t : ℕ) :
    (ofRat D x e₀ ι xs ys hxs hys).f (t : ℤ) = ∑ k ∈ Finset.range t, D.r (k : K) := by
  simp [ofRat, RatData.f]

theorem ofRat_d (D : RatData K) (x e₀ : K) (ι : ℕ → K) {n : ℕ} (xs ys : Fin n → ℤ)
    (hxs : Function.Injective xs) (hys : Function.Injective ys) (t : ℕ) :
    (ofRat D x e₀ ι xs ys hxs hys).d (t : ℤ) = x * ι t - e₀ + ∑ k ∈ Finset.range t, D.dr (k : K) := by
  simp [ofRat, RatData.diag, RatData.dsum]

/-- The Löwner matrix of a rational frame, entrywise: `(f_{t'} − f_t)/(t' − t) = (Σ_{t ≤ k < t'} r(k))/(t' − t)`
for nodes `t < t'` (telescoping). -/
theorem ofRat_f_sub (D : RatData K) (a b : ℕ) (hab : a ≤ b) :
    D.f b - D.f a = ∑ k ∈ Finset.Ico a b, D.r (k : K) := by
  unfold RatData.f
  rw [← Finset.sum_range_add_sum_Ico _ hab]
  ring

end CauchyFrame

end

end CatalanCore.Uniform.Content.Generic.HOL
