module

public import CatalanCore.Uniform.Decay.Machine.CurveIntegral

@[expose] public section

set_option linter.style.longLine false

/-! # The evaluator: what its proofs share -/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Set

/-- The majorant of a polynomial: absolute values of the coefficients, at `X`, `T`, `W`. -/
noncomputable def absVal {n : ℕ} (p : List (Term n)) (X : Fin n → ℝ) (T W : ℝ) : ℝ :=
  (p.map fun m => (|(m.a : ℝ)| + |(m.b : ℝ)|) * (∏ k, X k ^ m.e k) * T ^ m.i * W ^ m.j).sum

/-- The derivative of a polynomial in `y`. -/
def derivY {n : ℕ} (p : List (Term n)) : List (Term n) :=
  p.filterMap fun m => if m.j = 0 then none else some ⟨m.a * m.j, m.b * m.j, m.e, m.i, m.j - 1⟩

/-- `x` lies in the box `[lo, hi]`. -/
def InBox {n : ℕ} (lo hi : Fin n → ℚ) (x : Fin n → ℝ) : Prop := ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i

namespace CurveIntegral

variable {n : ℕ} (A : CurveIntegral n) (lo hi : Fin n → ℚ)

/-- On the piece between `a` and `b`: a root within `r` of `Φ` is within `ρ < r` of it, and there the integrand is within `ε` of
`G`. -/
structure PieceOK (a b : ℝ) (Φ G : ℝ → ℂ) (r ρ ε : ℝ) : Prop where
  continuousOn : ContinuousOn Φ (uIcc a b)
  integrable : IntervalIntegrable G volume a b
  lt : ρ < r
  stay : ∀ x, InBox lo hi x → ∀ t ∈ uIcc a b, ∀ z, polyVal A.P x t z = 0 → ‖z - Φ t‖ ≤ r → ‖z - Φ t‖ ≤ ρ
  near : ∀ x, InBox lo hi x → ∀ t ∈ uIcc a b, ∀ z, polyVal A.P x t z = 0 → ‖z - Φ t‖ ≤ ρ → polyVal A.den x t z ≠ 0 →
    ‖polyVal A.num x t z / polyVal A.den x t z - G t‖ ≤ ε

/-- The branch starts within `ρ` of `c`, at `t = 1/2`. -/
def StartOK (c : ℂ) (ρ : ℝ) : Prop := ∀ x, InBox lo hi x → ∀ y, A.IsBranch x y → ‖y (1 / 2) - c‖ ≤ ρ

/-- Pieces, end to end, from `a` (where the branch is within `ρ` of `c`) to `d`: the integral is within `E` of `I`. The pieces may
run in either direction. -/
inductive Chain : ℝ → ℂ → ℝ → ℝ → ℂ → ℝ → Prop
  | nil (a : ℝ) (c : ℂ) (ρ : ℝ) : Chain a c ρ a 0 0
  | cons {a b d : ℝ} {c I : ℂ} {Φ G : ℝ → ℂ} {ρ ρ' r ε E : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hp : A.PieceOK lo hi a b Φ G r ρ' ε)
      (hlink : ‖c - Φ a‖ + ρ ≤ r) (h : Chain b (Φ b) ρ' d I E) : Chain a c ρ d ((∫ t in a..b, G t) + I) (|b - a| * ε + E)

end CurveIntegral

end CatalanCore.Uniform.Decay.Machine
