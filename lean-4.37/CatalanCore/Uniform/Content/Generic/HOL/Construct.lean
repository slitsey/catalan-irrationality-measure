module

public import CatalanCore.Uniform.Content.Generic.HOL.Laurent

@[expose] public section

/-!
# The construction's form (CONTENT-CLASSFORM-SPEC §1.2–§1.4; ledger entry C07)

Over a field `K` (for the Gauss ring `K[X_γ]` of the spec take `K` to be the field of fractions or any
`K`-algebra: the identity is formal in the constants `Ω`, which are *data*, so it holds coefficient by
coefficient in the `X_γ`).

For a one-sided rational sum `Λ(g) = Σ_{k ≥ k₀} c(k) (D^J (g R))(k)` with `R = ∏ (t - b)^{ord b}`, the
value is (spec §1.2, F1 (1.1), Thm 2.1)

 `Σ_{pole a} Σ_{l=1}^{-ord a} A_{a,l}(gR) · w(a, l) + Λ_c(Poly(gR))`,

with `A_{a,l}` the coefficient of `(t - a)^{-l}` (partial fractions), `w` the weight of the pole
(constant `Ω` minus the finite window sum, times the jet factor and the exact unit scalar), `Poly` the
polynomial part of `gR` and `Λ_c` the functional on it (Eulerian / Bernoulli / 0).
-/

namespace CatalanCore.Uniform.Content.Generic.HOL

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The weight `R(t) = ∏_{b ∈ pts} (t - b)^{ord b}` as a rational function. -/
def wtRF (K : Type*) [Field K] (pts : Finset ℤ) (ord : ℤ → ℤ) : RatFunc K :=
  ∏ b ∈ pts, (algebraMap K[X] (RatFunc K) (Polynomial.X - Polynomial.C ((b : ℤ) : K))) ^ (ord b)

/-- `A_{a,l}(F)`: the coefficient of `(t - a)^{-l}` in the Laurent expansion of `F` at the integer `a`. -/
def Acoef (F : RatFunc K) (a : ℤ) (l : ℕ) : K := laurCoeff F (a : K) (-(l : ℤ))

/-- The polynomial part of a rational function (the Euclidean quotient `num / denom`). -/
def polyPart (F : RatFunc K) : K[X] := F.num / F.denom

/-- The finite window sum `Σ_{i=1}^{N} c(a + i) i^{-s}` between the pole `a` and the start. -/
def winSum (c : ℤ → K) (a : ℤ) (N : ℕ) (s : ℕ) : K :=
  ∑ i ∈ Finset.Icc 1 N, c (a + (i : ℤ)) * ((i : ℕ) : K) ^ (-(s : ℤ))

/-- The pole order `m_a = max (0, -ord a)`. -/
def poleOrdC (ord : ℤ → ℤ) (a : ℤ) : ℕ := (-(ord a)).toNat

/-- **A construction** in the sense of §1.4: the point data, the weight of every pole coefficient, and
the functional `Λ_c` on the polynomial part. -/
structure Construction (K : Type*) [Field K] where
  pts : Finset ℤ
  ord : ℤ → ℤ
  /-- the weight of the Laurent coefficient `l ≥ 1` at the pole `a` -/
  w : ℤ → ℕ → K
  /-- `Λ_c` on `Poly(gR)` -/
  Lc : K[X] →ₗ[K] K

/-- **`constructionForm`** (spec §1.4): `Σ_{a pole} Σ_{l=1}^{m_a} A_{a,l}(g R) · w(a, l) + Λ_c(Poly(g R))`. -/
def Construction.form (C : Construction K) (g : K[X]) : K :=
  (∑ a ∈ C.pts, ∑ l ∈ Finset.Icc 1 (poleOrdC C.ord a),
      Acoef (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) a l * C.w a l) +
    C.Lc (polyPart (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord))

/-- The point part (the finite points, without `Λ_c`). -/
def Construction.pointPart (C : Construction K) (g : K[X]) : K :=
  ∑ a ∈ C.pts, ∑ l ∈ Finset.Icc 1 (poleOrdC C.ord a),
      Acoef (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord) a l * C.w a l

theorem Construction.form_eq (C : Construction K) (g : K[X]) :
    C.form g = C.pointPart g + C.Lc (polyPart (algebraMap K[X] (RatFunc K) g * wtRF K C.pts C.ord)) := rfl

/-! ### Node families: the weight `w` of §1.2 -/

/-- The data of a one-sided rational sum with a jet operator `Σ_j c_j D^j / j!` (spec §1.2):
twist coefficient `c`, free constants `Ω(a, s)` per point, start `k₀`, scalar (the exact unit factor
`J!`, `q^{J+s}` of FLAG 10), jet operator. -/
structure NodeData (K : Type*) [Field K] where
  c : ℤ → K
  Ω : ℤ → ℕ → K
  k0 : ℤ
  scalar : K
  jet : JetOperator K

/-- `(-1)^j C(l + j - 1, j)`: the coefficient of the jet `D^j / j!` on `(t - a)^{-l}`. -/
def jetCoeff (K : Type*) [Field K] (l j : ℕ) : K := (-1) ^ j * ((Nat.choose (l + j - 1) j : ℕ) : K)

/-- **The weight of the Laurent coefficient `l` at the pole `a`** (spec §1.2):
`scalar · Σ_j c_j (-1)^j C(l+j-1, j) · (Ω(a, l+j) - Σ_{i=1}^{k₀-1-a} c(a+i) i^{-(l+j)})`. -/
def NodeData.weight (D : NodeData K) (a : ℤ) (l : ℕ) : K :=
  D.scalar * ∑ j : Fin (D.jet.J + 1), D.jet.c j * jetCoeff K l j *
    (D.Ω a (l + j) - winSum D.c a (D.k0 - 1 - a).toNat (l + j))

/-- The construction of a node family. -/
def NodeData.toConstruction (D : NodeData K) (pts : Finset ℤ) (ord : ℤ → ℤ) (Lc : K[X] →ₗ[K] K) :
    Construction K where
  pts := pts
  ord := ord
  w := D.weight
  Lc := Lc

/-! ### The polynomial part: Eulerian moments (twist `z ≠ 1`) -/

/-- `S_d = Σ_{k ≥ 0} z^k k^d` (rational continuation): `S_0 = 1/(1-z)`,
`(1 - z) S_d = z Σ_{j<d} C(d,j) S_j`. -/
def eulerMoment (z : K) : ℕ → K
  | 0 => 1 / (1 - z)
  | d + 1 => z / (1 - z) * ∑ j : Fin (d + 1), (Nat.choose (d + 1) j : K) * eulerMoment z j
decreasing_by exact j.2

/-- `Λ_z` on polynomials: `x^d ↦ S_d` (the Eulerian functional of [ADD] A.7; shifted to the start by
`Σ_{k ≥ k₀} z^k P(k) = z^{k₀} Λ_z(P(· + k₀))`). -/
def eulerFunctional (z : K) : K[X] →ₗ[K] K :=
  Polynomial.lsum (fun d => (LinearMap.id : K →ₗ[K] K).smulRight (eulerMoment z d))

/-- The start-shifted Eulerian functional: `P ↦ z^{k₀} Λ_z(P(· + k₀))`. -/
def eulerFunctionalStart (z : K) (k0 : ℕ) : K[X] →ₗ[K] K :=
  (z ^ k0 • eulerFunctional z) ∘ₗ (Polynomial.taylor (k0 : K))

/-- The zero functional (decaying families: `Λ_c(Poly) = 0`). -/
def zeroFunctional : K[X] →ₗ[K] K := 0

end

end CatalanCore.Uniform.Content.Generic.HOL
